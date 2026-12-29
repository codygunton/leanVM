module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Frame
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Inv

/-!
# An opcode handler's row piece (x86-64): the machine between the cuts

At a cut the piece's machine is on its segment as some `sc`, in the runtime `σc`, the tables `hc`
and `TABLE` `tbc` (`RC.Seg`): a step from the piece's entry `m` whose own writes `RC.W` are the
callees' stack and frame bytes off the rows' area.

- `Seg.on`, `Seg.frameOk`: the machine on its segment at a cut, its frame apart;
- `Seg.write`: the machine's own writes to the segment and the frame are a step;
- `Seg.callPre`: at a call, RSP `R - 8`, the callee's `SegCallPre`;
- `Seg.call`: a callee's `SegCallPost` is a step.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept Frame)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

namespace RC

/-- **The piece's own writes**: the callees' stack, frame bytes off the rows' area. -/
def W (r : RC) (p : BitVec 64) : Prop :=
  scratchRet r.m (r.c.S + 8) p ∨
    (InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ∧ ¬ rowsArea r.c.R p)

/-- **The machine at `d` on its segment as `sc`**, in the runtime `σc`, the tables `hc` and
`TABLE` `tbc`: a step from the piece's entry, the own ranges kept. -/
structure Seg [Kraken.Labels] (r : RC) (σc : RtState) (hc : SegHdrs) (sc : SegMem GPow)
    (tbc : Option GPowHdr) (d : MachineData) : Prop where
  own : sc.seg.own = r.s.seg.own
  step : SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
    r.W σc hc sc tbc r.m d
  /-- No byte is lost since the piece's entry: true of a claim's run (`RunCfg.Full`). -/
  kept : Kept r.m.dmem d.dmem

end RC

end

public section

variable [Host] {r : RC}

omit [Host] in
/-- A step to a machine of the same memory. -/
theorem SegStep.congr' [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {sa : BitVec 64}
    {h h' : SegHdrs} {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
    {gh : GPowHdr} {tb tb' : Option GPowHdr} {W : BitVec 64 → Prop} {m m1 m2 : MachineData}
    (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m m1) (hd : m2.dmem = m1.dmem) :
    SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m m2 where
  frame := Frame.congr hs.frame hd
  held := hd ▸ hs.held
  g := hs.g
  table := hs.table
  live := hs.live
  handed b hb := (hs.handed b hb).imp id fun h ↦ ⟨hd ▸ h.1, h.2⟩
  tableHanded b hb := ⟨hd ▸ (hs.tableHanded b hb).1, (hs.tableHanded b hb).2⟩
  empty := hs.empty
  hole p hp hn := by rw [hd]; exact hs.hole p hp hn

namespace RC

/-- The piece's entry is the step's start: a step from it. -/
theorem Loc.seg (P : r.Loc) : r.Seg r.σ r.h r.s r.tb r.m :=
  ⟨rfl, SegStep.of_writes (X := fun _ ↦ False) P.on.rt.2.1 P.on.rt.2.2.1 P.on.rt.2.2.2.2.1
    P.on.held.live (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
    (fun _ _ _ _ h ↦ h.elim) P.on.held rfl (fun _ h ↦ h.elim), fun _ h ↦ h⟩

/-- **The piece's writes are no read-only data.** -/
theorem Loc.W_ro (P : r.Loc) {p : BitVec 64} (hW : r.W p) : ¬ RoByte p := by
  intro hro
  have hnwF : NoWrap (frameReg r.c.R).1 (frameReg r.c.R).2 := P.fr.noWrap
  rcases hW with hs | ⟨hf, -⟩
  · obtain ⟨x, hx, -, hca, -⟩ := P.on.ro hro
    exact not_inRange_of_apart' hca.1 (stack_noWrap P.on.rt.1) hca.2.1 hx hs
  · have F := P.fr
    rcases hro with ((⟨l, hl, hin⟩ | hin) | hin | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩)
    · exact not_inRange_of_apart' (P.on.consts.1 l hl).2.2.1 hnwF
        (F.lookups l hl _ List.mem_cons_self) hin hf
    · rcases hin with hin | hin
      · exact not_inRange_of_apart' P.on.consts.2.2.1 hnwF F.frob hin hf
      · exact not_inRange_of_apart' P.on.consts.2.1.2.1.2.1 hnwF F.errno hin hf
    · exact not_inRange_of_apart' P.on.vtable.1.2 hnwF F.vtable hin hf
    · exact not_inRange_of_apart' (P.on.pool_solid (List.mem_append_left _
        (List.mem_append_left _ hx))).1 hnwF (F.pools x (List.mem_append_left _ hx)) hin hf
    · exact not_inRange_of_apart' (P.on.pool_solid (List.mem_append_left _
        (List.mem_append_right _ hx))).1 hnwF (F.pools x (List.mem_append_right _ hx)) hin hf
    · exact not_inRange_of_apart' (P.on.pool_solid (List.mem_append_right _ hx)).1 hnwF
        (F.segConsts x hx) hin hf

variable {σc : RtState} {hc : SegHdrs} {sc sc' : SegMem GPow} {tbc : Option GPowHdr}
  {d d' : MachineData}

/-- **At a cut the machine is on its segment**, RSP `R`. -/
theorem Seg.on (P : r.Loc) (hS : r.Seg σc hc sc tbc d) (hr : rspOf d = r.c.R)
    (hdf : d.df = false) :
    SegOn r.c.rt (r.c.S + 8) σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc d :=
  P.on.of_step hS.step (by rw [hr, P.mid.rsp]) hdf fun _ h ↦ P.W_ro h

/-- **At a cut the frame is apart from the machine.** -/
theorem Seg.frameOk (P : r.Loc) (hS : r.Seg σc hc sc tbc d) :
    FrameOk σc d.dmem r.c.R r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc ∧
      ∀ l ∈ lookupLabels, OffTable tbc [(addrOf l, 16)] :=
  FrameOk.of_step P.on P.fr P.lk hS.step

/-- **The machine's own writes are a step**: from a cut's machine `d` on its segment as `sc`,
memory changed only in `X` (what a call on the segment writes) and frame bytes off the rows'
area, RSP and the direction flag as the piece's: the machine at `d'` on its segment as `sc'`. -/
theorem Seg.write (P : r.Loc) (hS : r.Seg σc hc sc tbc d) (hr : rspOf d = r.c.R)
    (hdf : d.df = false) {X : BitVec 64 → Prop} (hk : Kept d.dmem d'.dmem)
    (hw : SameOutside d.dmem d'.dmem fun p ↦ X p ∨
      (InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ∧ ¬ rowsArea r.c.R p))
    (hown : sc'.seg.own = sc.seg.own) (hg : sc'.mem.g = sc.mem.g)
    (hX : ∀ p, X p → SegW r.c.sa hc sc.seg r.c.pg r.c.n p) {hc' : SegHdrs}
    (hH : SegHeld σc d'.dmem r.c.sa hc' sc' r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc)
    (hb : hc'.blocks = hc.blocks := by rfl)
    (he : ∀ c ∈ emptyCtrls hc', c ∈ emptyCtrls hc := by exact fun _ h ↦ h) :
    r.Seg σc hc' sc' tbc d' := by
  have O := Seg.on P hS hr hdf
  have F := (Seg.frameOk P hS).1
  have H := O.held
  have hnwP : ∀ i < r.c.n, NoWrap (r.c.pg i) (cellBytes * pageCells) := fun i hi ↦
    H.disj.1 _ (by
      simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append]
      exact .inr (.inr (.inr (.inl (.inl (List.mem_map.2 ⟨_, List.mem_range.2 hi, rfl⟩))))))
  have hs2 : SegStep r.c.rt (r.c.S + 8) σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc
      r.W σc hc' sc' tbc d d' :=
    SegStep.of_writes_hdrs O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1 H.live hk hw
      (fun p hp ↦ hp.elim (fun h ↦ .inl (hX p h)) fun h ↦ .inr (.inr h))
      (fun p hp ho ↦ hp.elim
        (fun h ↦ H.notOwned p (Arith.Reads.RC.segW_regions (hX p h) hnwP) ho)
        fun h ↦ F.notOwned p ⟨_, List.mem_singleton_self _, h.1⟩ ho)
      (fun l hl i hi hp ↦ hp.elim
        (fun h ↦ by
          obtain ⟨x, hx, hin⟩ := Arith.Reads.RC.segW_regions (ga := r.c.ga) (pgt := r.c.pgt)
            (gh := r.c.gh) (t := sc.mem.g) (hX _ h) hnwP
          exact H.got x hx l hl i hi hin)
        fun h ↦ F.got l hl i hi h.1)
      hb he hH hg
      fun p hp ↦ hp.elim (fun h ↦ H.isSome_of_regions (Arith.Reads.RC.segW_regions (hX p h) hnwP))
        fun h ↦ mapped_byte F.mapped h.1
  exact ⟨hown.trans hS.own, (SegStep.trans P.on.rt.2.2.1 P.on.held.live hS.step hs2 hS.own
    fun p h1 h2 ↦ absurd (by unfold scratchRet at h1 ⊢; rw [hr, ← P.mid.rsp]; exact h1) h2).mono
    fun p hp ↦ hp.elim id id, hS.kept.trans hk⟩

/-- **At a call** (RSP `R - 8`, the direction flag clear): the callee's `SegCallPre`. -/
theorem Seg.callPre (P : r.Loc) (hS : r.Seg σc hc sc tbc d) (hr : rspOf d = r.c.R - 8#64)
    (hdf : d.df = false) :
    SegCallPre r.c.rt r.c.S σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc d := by
  let m' : MachineData := { d with regs := d.regs.set64 .rsp r.c.R }
  have hr' : rspOf m' = r.c.R := by
    show (d.regs.set64 .rsp r.c.R).get64 .rsp = _
    exact get64_set64_self _ _ _
  have hS' : r.Seg σc hc sc tbc m' := ⟨hS.own, SegStep.congr' hS.step rfl, hS.kept⟩
  exact SegOn.call (Seg.on P hS' hr' hdf) (Seg.frameOk P hS').1 hr' P.align hr hdf
    (fun _ h ↦ h) (fun _ _ ↦ rfl)

/-- A callee's stack at `R - 8` lies in the piece's callees' window. -/
theorem scratch_ret (P : r.Loc) (hr : rspOf d = r.c.R - 8#64) {p : BitVec 64}
    (h : scratch d r.c.S p) : scratchRet r.m (r.c.S + 8) p := by
  have hT1 := P.on.rt.1.1
  have hT2 := P.on.rt.1.2.1
  rw [P.mid.rsp] at hT1 hT2
  unfold scratch at h
  rw [hr] at h
  obtain ⟨w1, w2, -⟩ := FrameAddress.window_iff (p := p) hT1 hT2
  rw [w2] at h
  unfold scratchRet
  rw [P.mid.rsp, w1]
  omega

/-- **A callee's return is a step**: from the call's machine `d` (RSP `R - 8`) on its segment, the
callee's `SegCallPost` to `d'`, its own writes `W'` frame bytes off the rows' area (a result in the
frame): the machine at `d'` on its segment as the callee left it. -/
theorem Seg.callW (P : r.Loc) (hS : r.Seg σc hc sc tbc d) (hr : rspOf d = r.c.R - 8#64)
    {W' : BitVec 64 → Prop} {ret : SegHdrs → MachineData → Prop}
    (hW' : ∀ p, W' p → InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ∧ ¬ rowsArea r.c.R p)
    (hown : sc'.seg.own = sc.seg.own) (hk : Kept d.dmem d'.dmem)
    (hp : SegCallPost r.c.rt r.c.S σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc sc' W' ret
      d d') :
    ∃ σ' h' tb', Saved d d' ∧ d'.df = false ∧ r.Seg σ' h' sc' tb' d' ∧ ret h' d' := by
  obtain ⟨σ', h', tb', hsv, hdf, hs2, hret⟩ := SegStep.of_post hp
  refine ⟨σ', h', tb', ⟨hsv, hk⟩, hdf, ⟨hown.trans hS.own, ?_, hS.kept.trans hk⟩, hret⟩
  exact (SegStep.trans P.on.rt.2.2.1 P.on.held.live hS.step hs2 hS.own fun p h1 h2 ↦
    FrameAddress.out_window P.hf hr h1 h2).mono fun p hp ↦ hp.elim id fun h ↦ h.elim
      (fun h ↦ .inl (scratch_ret P hr h)) fun h ↦ .inr (hW' p h)

/-- **A callee's return is a step**, the callee writing nothing of its own. -/
theorem Seg.call (P : r.Loc) (hS : r.Seg σc hc sc tbc d) (hr : rspOf d = r.c.R - 8#64)
    {W' : BitVec 64 → Prop} {ret : SegHdrs → MachineData → Prop}
    (hW' : ∀ p, ¬ W' p) (hown : sc'.seg.own = sc.seg.own) (hk : Kept d.dmem d'.dmem)
    (hp : SegCallPost r.c.rt r.c.S σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc sc' W' ret
      d d') :
    ∃ σ' h' tb', Saved d d' ∧ d'.df = false ∧ r.Seg σ' h' sc' tb' d' ∧ ret h' d' :=
  Seg.callW P hS hr (fun p h ↦ (hW' p h).elim) hown hk hp

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
