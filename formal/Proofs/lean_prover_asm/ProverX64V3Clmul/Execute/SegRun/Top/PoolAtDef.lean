module

public import ProverX64V3Clmul.Execute.SegRun.Top.ColdMove
public import ProverX64V3Clmul.Execute.SegRun.Top.LinksMoveDef
public import ProverX64V3Clmul.Execute.SegRun.Top.PoolStartPart
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.CallDef

/-!
# Part of `PoolAt` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.PoolAt`:
`itOf`, `poolAt`, `PoolAt`, `ColdWrites`, `step`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Hints (GPowHdr TableMem)

@[expose] public section

/-- `IN_TASK`'s address on the calling thread. -/
def itOf [Kraken.Labels] (c : Ctx) : BitVec 64 := c.σ0.tls 0 + addrOf inTaskDtpoffLabel

/-- **The call may write what the dispatch that sets the pool up writes.** The same at each point of the call. -/
def ColdWrites [Kraken.Labels] (c : Ctx) (off : Nat) (line : BitVec 64 × Nat) : Prop :=
  ∀ q, ColdWr (c.σ0.tls 0) c.threads off line q → c.E.writes c.m0 q

/-- **The pool's state at a cut**, for the call's blocks `lv`, `TABLE` at `tb`, memory `d`, the runtime at `σ`. Only a dispatch and the call's end use the pool
(`pool`, `clear`, `links`), in an environment that `finish` takes (`ReadsOff`); the code between them runs in each environment. -/
structure PoolAt [Host] (c : Ctx) (σ : RtState) (tb : Option GPowHdr) (lv : List Region) (d : DataMem) : Prop where
  pool : ReadsOff c → (∃ P l, PoolSite c P σ l tb lv d ∧ P.tbs 0 = c.σ0.tls 0 ∧ PoolHeld c P σ l d) ∨
    ∃ I off line, ColdSite I c σ (c.σ0.tls 0) off line d ∧ ColdOff I c (c.σ0.tls 0) line tb lv ∧ ColdWrites c off line
  /-- The frame's word `64` has `IN_TASK`'s address, which `__tls_get_addr` gave before the loop. -/
  inTask : WordAt d (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat
  /-- `IN_TASK` is clear: no job of this thread runs. -/
  clear : ReadsOff c → WordAt d (itOf c) 1 0
  /-- A links' table with no bucket has hashbrown's static group, which no dispatch writes. -/
  links : ReadsOff c → ExecOnce.LinksStatic d c.ma
  /-- The code adds `TOPOLOGY`'s two counts in 64 bits. -/
  threads : c.threads < 2 ^ 64

end

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {lv lv' rs : List Region} {tb tb' : Option GPowHdr} {d d' : DataMem} {it : BitVec 64}

/-- **A cut after a dispatch has the pool's state.** -/
theorem SiteIn.poolAt (h : SiteIn c σ tb lv d) (so : Sofar c σ lv tb d) (hT : 0 < c.threads) (hls : ExecOnce.LinksStatic d c.ma) : PoolAt c σ tb lv d := by
  obtain ⟨P, l, h, hh⟩ := h
  have h0 : P.tbs 0 = c.σ0.tls 0 := (h.ctx.tls 0 hT).2.2.2.2.1.symm.trans (congrFun so.threads.1 0)
  have e : (site c P σ l d).it = itOf c := congrArg (· + addrOf inTaskDtpoffLabel) h0
  exact ⟨fun hr ↦ .inl ⟨P, l, h.toPoolSite, h0, hh hr⟩, e ▸ h.inTask, fun _ ↦ e ▸ h.clear, fun _ ↦ hls, Nat.lt_trans h.ctx.T59 (by decide)⟩

/-- **The pool's state across a step** (`SiteStep`). `hw`: the frame's word `64` still has `IN_TASK`'s address; `hlv`, `htb`: where the call's blocks after the step
and `TABLE`'s memory come from. -/
theorem PoolAt.step (h : PoolAt c σ tb lv d) (hL : Layout c) (so : Sofar c σ lv tb d) (H : SiteStep c σ tb lv rs d σ' d')
    (so' : Sofar c σ' lv' tb' d') (hlv : ∀ b ∈ lv', ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone ∨ InRegions lv q)
    (htb : ∀ q, TableMem tb' q → TableMem tb q ∨ ∃ b ∈ σ'.live, InRange b.1 b.2 q ∧
      ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone ∨ InRegions lv q)
    (hw : WordAt d' (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat) (hk : WalkMem.LinksKept c.ma d d') :
    PoolAt c σ' tb' lv' d' := by
  have hO := hL.objs_noWrap
  refine ⟨fun hr ↦ ?_, hw, fun hr ↦ ?_, fun hr ↦ (h.links hr).kept hk, h.threads⟩
  · rcases h.pool hr with ⟨P, l, hP, h0⟩ | ⟨I, off, line, hC, hoff, hl⟩
    · exact .inl ⟨P, l, hP.step so H so' hO hlv htb, h0.1, h0.2.step hP so H⟩
    · have h2 := hC.step hoff H so' hlv hL.hole fun q hq ↦ (htb q hq).imp_right fun ⟨_, _, hin, hs⟩ ↦ hs q hin
      exact .inr ⟨I, off, line, h2.1, h2.2, hl⟩
  · rcases h.pool hr with ⟨P, l, hP, h0⟩ | ⟨I, off, line, hC, hoff, -⟩
    · have e : (site c P σ l d).it = itOf c := congrArg (· + addrOf inTaskDtpoffLabel) h0.1
      exact (h.clear hr).of_agree fun i hi ↦ (H.needed hP so (.inl (.inr (.inl (e ▸ inRange_ofLt hi))))).1
    · refine (h.clear hr).of_agree fun i hi ↦ H.same _ fun h' ↦ ?_
      have hB : ColdByte I (c.σ0.tls 0) line (itOf c + BitVec.ofNat 64 i) := .inl ⟨_, hC.it_region, inRange_ofLt hi⟩
      obtain ⟨h1, h2, h3⟩ := hC.byte hB
      rcases h' with h' | h' | h' | h' | h'
      · exact h2 h'
      · exact not_none h1 h'
      · exact h3 h'
      · exact (hoff _ hB).1 h'
      · exact (hoff _ hB).2 h'

end

end ProverX64V3Clmul.Execute.SegRun.Top
