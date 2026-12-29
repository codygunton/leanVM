module

public import ProverX64V3Clmul.Execute.SegRun.Top.PoolAt

/-!
# The pool's state before the frame's word is written (x86-64)

`PoolAt` holds the frame's word `64`, which the prologue of `segments::run` writes. `PoolRest` is `PoolAt` without it, so it can hold at
the function's entry. Each step keeps it (`PoolRest.step`, `write`, `call`); with the word it is `PoolAt` (`PoolRest.poolAt`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

@[expose] public section

/-- **The pool's state**, with no fact about the call's frame: set up, or cold, and `IN_TASK` clear. -/
structure PoolRest [Host] (c : Ctx) (σ : RtState) (tb : Option GPowHdr) (lv : List Region) (d : DataMem) : Prop where
  pool : ReadsOff c → (∃ P l, PoolSite c P σ l tb lv d ∧ P.tbs 0 = c.σ0.tls 0 ∧ PoolHeld c P σ l d) ∨
    ∃ I off line, ColdSite I c σ (c.σ0.tls 0) off line d ∧ ColdOff I c (c.σ0.tls 0) line tb lv ∧ ColdWrites c off line
  clear : ReadsOff c → WordAt d (itOf c) 1 0
  links : ReadsOff c → ExecOnce.LinksStatic d c.ma
  threads : c.threads < 2 ^ 64

end

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {lv lv' rs : List Region} {tb tb' : Option GPowHdr} {d d' : DataMem}

/-- With the frame's word it is `PoolAt`. -/
theorem PoolRest.poolAt (h : PoolRest c σ tb lv d) (hw : WordAt d (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat) :
    PoolAt c σ tb lv d := ⟨h.pool, hw, h.clear, h.links, h.threads⟩

/-- **The pool's state across a step** (`PoolAt.step`, without the frame's word). -/
theorem PoolRest.step (h : PoolRest c σ tb lv d) (hL : Layout c) (so : Sofar c σ lv tb d)
    (H : SiteStep c σ tb lv rs d σ' d') (so' : Sofar c σ' lv' tb' d')
    (hlv : ∀ b ∈ lv', ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone ∨ InRegions lv q)
    (htb : ∀ q, TableMem tb' q → TableMem tb q ∨ ∃ b ∈ σ'.live, InRange b.1 b.2 q ∧
      ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone ∨ InRegions lv q) (hk : WalkMem.LinksKept c.ma d d') :
    PoolRest c σ' tb' lv' d' := by
  have hO := hL.objs_noWrap
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_, fun hr ↦ (h.links hr).kept hk, h.threads⟩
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

/-- The call's own writes. -/
theorem PoolRest.write (h : PoolRest c σ tb lv d) (hL : Layout c) (so : Sofar c σ lv tb d) (so' : Sofar c σ lv tb d')
    {W : BitVec 64 → Prop} (hW : ∀ p, W p → Wable c lv p) (hWm : ∀ p, W p → ¬ InRange c.ma WalkMem.memBytes p) (hso : SameOutside d d' W) (hk : Kept d d') :
    PoolRest c σ tb lv d' :=
  h.step hL so (.of_write hW hso hk) so' (fun b hb _ hq ↦ .inr (.inr ⟨b, hb, hq⟩)) (fun _ hq ↦ .inl hq) (.of_same fun q hq ↦ hso q fun h ↦ hWm q h hq)

/-- **A call into the runtime** that hands out no block. -/
theorem PoolRest.call {m m' : MachineData} (h : PoolRest c σ tb lv m.dmem) (hL : Layout c) (so : Sofar c σ lv tb m.dmem)
    (so' : Sofar c σ' lv tb m'.dmem) {S' : Nat} (hsc : ∀ p, scratch m S' p → scratch c.m0 (c.S + segRunFrame) p)
    (hpost : RtPost c.rt S' σ σ' (fun _ ↦ False) m m') (hlive : σ'.live = σ.live) : PoolRest c σ' tb lv m'.dmem :=
  have H := SiteStep.of_call (tb := tb) (nb := []) (lv := lv) hsc (fun _ h ↦ h.elim) hpost
    (fun p hp ↦ (hpost.2.2.2.2.1 p hp).imp_right fun h ↦ h.resolve_right id) (fun _ hb ↦ absurd hb List.not_mem_nil)
    fun x ↦ by rw [hlive]; simp
  h.step hL so H.1 so' H.2 (fun _ hq ↦ .inl hq) (.of_same fun q hq ↦ hpost.2.2.2.1 q fun hc ↦ by
    have hs := (so.mem_byte hL hq).1
    rcases hc with hc | hc | hc | hc
    · exact hs.1.1 hc
    · exact hs.2 (scratchRet_of_scratch (hsc q hc))
    · exact hc
    · exact isSome_isNone hs.1.2 hc)

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.PoolRest.call
