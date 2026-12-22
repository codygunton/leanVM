module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Slot
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Call
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(a)`, `written(b)`'s frame

The piece runs its cuts (`ObsAB.Cuts`) as `At2` over its own entry `m` (`ObsAPre`), with `fsz = 8`
(ghost 17 is `R - 8`). Its context `PC`: the handler's `OpCtx`, the cells, the machine `s` at `m`
in the runtime `σ`, the tables `h` and `TABLE` `tb` (`Mid`'s witnesses), as a handler's context
(`PC.ctx`), so `FrameAddress`' outer memory `Out` and its lemmas serve. At each cut the machine is
on its segment as some `sc` in tables `hc` (`PC.SegH`): a step from `m` whose own writes `PC.W` are
the callees' stack and frame bytes off the rows' area.

- `PC.Pre.hf`, `PC.Pre.W_ro`: the piece's frame; its writes are no read-only data;
- `PC.SegH.on`, `PC.SegH.frameOk`: the machine on its segment at a cut, the frame apart;
- `PC.SegH.write`: the machine's own writes, a step; `PC.SegH.call`: a callee's step;
- `entry_at`: the entries 6275 and 6287 are at the cuts `E1`, `E2`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg frameW out_window)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The piece's context**: the handler's, the cells, the machine `s` at the piece's entry `m`
in the runtime `σ`, the tables `h` and `TABLE` `tb`. -/
structure PC where
  c : OpCtx
  aa : Nat
  ab : Nat
  ac : Nat
  s : SegMem GPow
  m : MachineData
  σ : RtState
  h : SegHdrs
  tb : Option GPowHdr

namespace PC

/-- The piece's entry as a handler's context. -/
def ctx (r : PC) : HCtx := { r.c.toHCtx with σ := r.σ, h := r.h, s := r.s, tb := r.tb, m0 := r.m }

/-- What the piece's callees write outside its cuts' regions, or what was not data memory. -/
def OutU [Kraken.Labels] (r : PC) (_ : Nat → BitVec 64) (p : BitVec 64) : Prop :=
  Out r.ctx p ∨ Unm r.m p

/-- **The piece's own writes**: the callees' stack, frame bytes off the rows' area. -/
def W (r : PC) (p : BitVec 64) : Prop :=
  scratchRet r.m (r.c.S + 8) p ∨
    (InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ∧ ¬ rowsArea r.c.R p)

/-- **The piece's precondition**: `ObsAPre` at `m`, `Mid`'s witnesses `σ`, `h`, `tb`. -/
structure Pre [Kraken.Labels] (r : PC) : Prop where
  pre : ObsAPre r.c r.aa r.ab r.ac r.s r.m
  step : SegStep r.c.rt (r.c.S + 8) r.c.σ r.c.sa r.c.h r.c.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh
    r.c.tb r.c.W r.σ r.h r.s r.tb r.c.m0 r.m
  rows : RowsAt r.σ r.m.dmem r.c.R r.s.seg r.c.rs
  on : SegOn r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb r.m
  fr : FrameOk r.σ r.m.dmem r.c.R r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
  lk : ∀ l ∈ lookupLabels, OffTable r.tb [(addrOf l, 16)]
  off : RowsOff r.c r.h r.s r.tb

/-- **The machine at `d` on its segment as `sc` in the tables `hc`**: a step from the piece's
entry, the own ranges kept. -/
def SegH [Kraken.Labels] (r : PC) (sc : SegMem GPow) (hc : SegHdrs) (d : MachineData) : Prop :=
  sc.seg.own = r.s.seg.own ∧ ∃ σc tbc, SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg
    r.c.pgt r.c.ga r.c.n r.c.gh r.tb r.W σc hc sc tbc r.m d

/-- **The ghosts every cut keeps**: the frame, the segment, the cells. -/
structure Gh (r : PC) (g : Nat → BitVec 64) : Prop where
  base : g 17 = r.c.R - 8#64
  sa : g 20 = r.c.sa
  aa : g 56 = BitVec.ofNat 64 r.aa
  ab : g 57 = BitVec.ofNat 64 r.ab

/-- **The entry's ghosts**: the fixed ones of `m` with `fsz = 8`; the segment, the cells. -/
def gE [Kraken.Labels] (r : PC) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG r.m 8 j
  else if j = 20 then r.c.sa else if j = 56 then BitVec.ofNat 64 r.aa
  else if j = 57 then BitVec.ofNat 64 r.ab else 0

end PC

end

public section

variable [Host] {k : Nat} {r : PC}

namespace PC

/-- The piece's entry is a handler's frame. -/
theorem Pre.hf (P : r.Pre) : HFrame r.ctx where
  rsp := P.pre.rsp
  on := P.on
  align := P.pre.align
  frame := P.fr
  lookupsOff := P.lk

/-- **The piece's writes are no read-only data.** -/
theorem Pre.W_ro (P : r.Pre) {p : BitVec 64} (hW : r.W p) : ¬ RoByte p := by
  intro hro
  have hnwF : NoWrap (frameReg r.c.R).1 (frameReg r.c.R).2 := P.fr.noWrap
  rcases hW with hs | ⟨hf, -⟩
  · obtain ⟨x, hx, -, hca, -⟩ := P.on.ro hro
    exact not_inRange_of_apart' hca.1 (stack_noWrap P.on.rt.1) hca.2.1 hx hs
  · have F := P.fr
    rcases hro with ((⟨l, hl, hin⟩ | hin) | hin | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩)
    · exact not_inRange_of_apart' (P.on.consts.1 l hl).2.2.1 hnwF
        (F.lookups l hl _ List.mem_cons_self) hin hf
    · exact not_inRange_of_apart' P.on.consts.2.2.1 hnwF F.frob hin hf
    · exact not_inRange_of_apart' P.on.vtable.1.2 hnwF F.vtable hin hf
    · exact not_inRange_of_apart' (P.on.pool_solid (List.mem_append_left _
        (List.mem_append_left _ hx))).1 hnwF (F.pools x (List.mem_append_left _ hx)) hin hf
    · exact not_inRange_of_apart' (P.on.pool_solid (List.mem_append_left _
        (List.mem_append_right _ hx))).1 hnwF (F.pools x (List.mem_append_right _ hx)) hin hf
    · exact not_inRange_of_apart' (P.on.pool_solid (List.mem_append_right _ hx)).1 hnwF
        (F.segConsts x hx) hin hf


variable {sc sc' : SegMem GPow} {hc h2 : SegHdrs} {σc σ2 : RtState} {tbc tb2 : Option GPowHdr}
  {d d' d1 d2 : MachineData}

/-- **At a cut the machine is on its segment**, RSP `R`. -/
theorem step_on (P : r.Pre)
    (hs : SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
      r.W σc hc sc tbc r.m d)
    (hr : rspOf d = r.c.R) (hdf : d.df = false) :
    SegOn r.c.rt (r.c.S + 8) σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc d :=
  P.on.of_step hs (by rw [hr, P.pre.rsp]) hdf fun _ h ↦ P.W_ro h

/-- **At a cut the frame is apart from the machine.** -/
theorem step_frameOk (P : r.Pre)
    (hs : SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
      r.W σc hc sc tbc r.m d) :
    FrameOk σc d.dmem r.c.R r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc :=
  (FrameOk.of_step P.on P.fr P.lk hs).1

/-- **A step of the machine at RSP `R`** after the piece's: the two are one, its writes the
piece's. -/
theorem SegH.of_step (P : r.Pre) (hown : sc.seg.own = r.s.seg.own)
    (hs : SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
      r.W σc hc sc tbc r.m d)
    (hr : rspOf d = r.c.R)
    {W2 : BitVec 64 → Prop}
    (hs2 : SegStep r.c.rt (r.c.S + 8) σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc W2 σ2
      h2 sc' tb2 d d')
    (hW : ∀ p, W2 p → r.W p) (hown' : sc'.seg.own = sc.seg.own) : r.SegH sc' h2 d' :=
  ⟨hown'.trans hown, σ2, tb2, (SegStep.trans P.on.rt.2.2.1 P.on.held.live hs hs2 hown
    fun p h1 h2 ↦ absurd (by unfold scratchRet at h1 ⊢; rw [hr, ← P.pre.rsp]; exact h1) h2).mono
    fun p hp ↦ hp.elim id (hW p)⟩

/-- **The machine's own writes to the frame are a step**, off the rows' area. -/
theorem SegH.frame (P : r.Pre) (hS : r.SegH sc hc d) (hr : rspOf d = r.c.R)
    (hdf : d.df = false) (hk : Kept d.dmem d'.dmem)
    (hw : SameOutside d.dmem d'.dmem fun p ↦
      InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ∧ ¬ rowsArea r.c.R p) :
    r.SegH sc hc d' := by
  obtain ⟨hown, σc, tbc, hs⟩ := hS
  have O := step_on P hs hr hdf
  have F := step_frameOk P hs
  refine SegH.of_step P hown hs hr (SegStep.of_writes O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1
    O.held.live hk hw (fun p hp ↦ .inr hp)
    (fun p hp ho ↦ F.notOwned p ⟨_, List.mem_singleton_self _, hp.1⟩ ho)
    (fun l hl i hi hp ↦ F.got l hl i hi hp.1)
    (O.held.agree hk fun p hp ↦ hw p fun h ↦ foot_not_frame O.held F hp h.1) rfl)
    (fun p hp ↦ .inr hp) rfl

/-- **A callee's step**: the machine on its segment at the call (RSP `R - 8`), a step of the
callee with `S` bytes of stack whose writes are its stack or the piece's. -/
theorem SegH.call (P : r.Pre) (hown : sc.seg.own = r.s.seg.own)
    (hs : SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
      r.W σc hc sc tbc r.m d1)
    (hr1 : rspOf d1 = r.c.R - 8#64) {W2 : BitVec 64 → Prop}
    (hs2 : SegStep r.c.rt r.c.S σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc W2 σ2
      h2 sc' tb2 d1 d2)
    (hW : ∀ p, W2 p → scratch d1 r.c.S p ∨ r.W p) (hown' : sc'.seg.own = sc.seg.own) :
    r.SegH sc' h2 d2 := by
  have H := P.hf
  have hT1 := P.on.rt.1.1
  have hT2 := P.on.rt.1.2.1
  rw [P.pre.rsp] at hT1 hT2
  refine ⟨hown'.trans hown, σ2, tb2, (SegStep.trans P.on.rt.2.2.1 P.on.held.live hs hs2 hown
    fun p h1 h2 ↦ out_window H hr1 h1 h2).mono fun p hp ↦ hp.elim id fun h ↦ ?_⟩
  rcases hW p h with h | h
  · refine .inl ?_
    unfold scratch at h
    unfold scratchRet
    rw [hr1] at h
    rw [P.pre.rsp]
    obtain ⟨w1, w2, -⟩ := FrameAddress.window_iff (p := p) hT1 hT2
    rw [w1]; rw [w2] at h
    omega
  · exact h

end PC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
