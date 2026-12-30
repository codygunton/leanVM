module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fresh
public import ProverX64V3Clmul.Execute.SegRun.Top.LayoutPre
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PartCounts
import ProverAsm.Heavy

/-!
# The serial part's facts after a setup of the pool (x86-64)

A dispatch that sets the pool up goes on as the call from the runtime and memory at the setup's end (`Ctx.fresh`). The addresses,
the placed code and the callees are the same, so the later passes run as before.

- `Layout.fresh`: the address facts;
- `JoinLib.fresh`: all that the serial part takes, from `EntryPre` of the new context.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (JoinLib)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)

public section

variable [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem} {W : BitVec 64 → Prop} {q : BitVec 64}

/-- **The address facts** of the new context. `stay`: a byte that was the program's at the entry, in none of the caller's blocks, is so where
the new context starts. -/
theorem Layout.fresh (h : Layout c) (so : Sofar (c.fresh σ lv tb d W) σ lv tb d)
    (stay : ∀ q, ¬ c.σ0.own q → ¬ InRegions c.bl0 q → (c.m0.dmem.get? q).isSome → ¬ σ.own q ∧ ¬ InRegions lv q ∧ (d.get? q).isSome)
    (hole : HoleKept c.m0 (c.virt d)) : Layout (c.fresh σ lv tb d W) where
  noWrap := h.noWrap
  mapped r hr := by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (show r ∈ baseRegions c from hr)
    have all : ∀ {r : Region}, (∀ q, InRange r.1 r.2 q → (d.get? q).isSome) → NoWrap r.1 r.2 → Mapped d r.1 r.2 := fun h _ i hi ↦
      h _ (inRange_off0 hi)
    have hn := h.noWrap r (show r ∈ baseRegions c from hr)
    refine all (fun q hq ↦ ?_) hn
    simp only [baseRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    have got : ∀ {l : Label}, l ∈ runtimeSyms → InRange (gotAddr l) 8 q → (d.get? q).isSome := fun hl hq ↦ by
      have := (so.got.1 _ hl).1.1 _ hq
      rwa [ProverX64V3Clmul.Runtime.addr_of_sub'] at this
    have ent : InRegions [(c.pl, 48), (addrOf ProverAsm.Runtime.topologyLabel, 20)] q → (d.get? q).isSome := fun hq ↦
      have ⟨a1, a2, a3⟩ := h.entry0 q hq
      (stay _ a1 a2 a3).2.2
    have pool : ∀ {t : Label × List UInt8}, t ∈ ExecOnce.runRoData → InRange (addrOf t.1) 16 q → (d.get? q).isSome := fun ht hq ↦ by
      obtain ⟨a1, a2, a3⟩ := h.runRo0 _ ht _ hq
      have := (stay _ a1 a2 a3).2.2
      rwa [ProverX64V3Clmul.Runtime.addr_of_sub'] at this
    have obj : ∀ {o : Region}, o ∈ objRegions c → InRange o.1 o.2 q → (d.get? q).isSome := fun ho hq ↦
      (so.wOk q (.inr ⟨_, List.mem_append_left _ ho, hq⟩)).2.2.2.2
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact so.stack_mapped (so.frame_stack hq)
    · exact obj (o := (c.res, 104)) List.mem_cons_self hq
    · exact ent ⟨_, List.mem_cons_self, hq⟩
    · exact obj (o := (c.ma, 768)) (.tail _ List.mem_cons_self) hq
    · exact obj (o := (c.ra, 288)) (.tail _ (.tail _ List.mem_cons_self)) hq
    · exact obj (o := (c.la, 24)) (.tail _ (.tail _ (.tail _ List.mem_cons_self))) hq
    · exact got (by decide) hq
    · exact got (by decide) hq
    · exact got (by decide) hq
    · exact got (by decide) hq
    · exact pool (t := (Serial.lcpi0, _)) List.mem_cons_self hq
    · exact pool (t := (Serial.lcpi1, _)) (.tail _ List.mem_cons_self) hq
    · exact ent ⟨_, .tail _ List.mem_cons_self, hq⟩
  apart := h.apart
  align := h.align
  lcpi := h.lcpi
  runRo0 t ht i hi := by
    obtain ⟨a1, a2, a3⟩ := h.runRo0 t ht i hi
    exact stay _ a1 a2 a3
  entry0 p hp := by
    obtain ⟨a1, a2, a3⟩ := h.entry0 p hp
    exact stay _ a1 a2 a3
  planHeadOff := h.planHeadOff
  runOff := h.runOff
  hole p hp := hole p hp (h.hole p hp)

/-- **What the serial part takes, of the context after a setup of the pool.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Serial.JoinLib.fresh (J : JoinLib c) (so : Sofar (c.fresh σ lv tb d W) σ lv tb d)
    (stay : ∀ q, ¬ c.σ0.own q → ¬ InRegions c.bl0 q → (c.m0.dmem.get? q).isSome → ¬ σ.own q ∧ ¬ InRegions lv q ∧ (d.get? q).isSome)
    (hole : HoleKept c.m0 (c.virt d)) (hpre : EntryPre (c.fresh σ lv tb d W)) : JoinLib (c.fresh σ lv tb d W) where
  lib :=
    { placed := J.lib.placed
      pre := hpre
      layout := J.lib.layout.fresh so stay hole
      kit := J.lib.kit
      align := J.lib.align
      malloc := J.lib.malloc
      free := J.lib.free }
  counts := ⟨J.counts.args, J.counts.own, J.counts.bcmp, J.counts.alloc, J.counts.calloc, J.counts.grow, J.counts.extend⟩
  reserve := J.reserve
  push := J.push
  inv := J.inv

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Layout.fresh
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.JoinLib.fresh
