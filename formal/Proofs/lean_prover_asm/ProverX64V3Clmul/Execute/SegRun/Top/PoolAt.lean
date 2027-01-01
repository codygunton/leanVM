module

public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.ColdMove
public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Top.LinksMove
public import ProverX64V3Clmul.Execute.SegRun.Top.PoolStart
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.SiteMove

/-!
# The pool's state at the cuts of `segments::run` before a dispatch (x86-64)

From its entry on the call has a pool that is set up (`PoolSite`), or with two threads or more one that is not (`ColdSite`): the segments' dispatch
sets it up. `PoolAt` is either, with what a dispatch may change of it (`PoolHeld`, `ColdWrites`). Each step of the call keeps it (`PoolAt.step`): the call's own writes, a call of the runtime, a `free` of the call's
blocks, a call that changes the objects. `SiteIn.poolAt`: from `SiteIn`, which the cuts from the dispatch on have.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Hints (GPowHdr TableMem TableStep tableNew)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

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

/-- The frame's word names `IN_TASK`. -/
theorem PoolAt.it_eq (h : PoolAt c σ tb lv d) (hs : HeadSlots c it d) : it = itOf c :=
  BitVec.eq_of_toNat_eq (hs.inTask.2.symm.trans h.inTask.2)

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

/-- Fewer of the call's blocks, or in another order. -/
theorem PoolAt.sub (h : PoolAt c σ tb lv d) (hs : ∀ b ∈ lv', b ∈ lv) : PoolAt c σ tb lv' d where
  pool := fun hr ↦ (h.pool hr).imp (fun ⟨P, l, hP, h0⟩ ↦ ⟨P, l, { hP with blks := fun b hb ↦ hP.blks b (hs b hb) }, h0⟩)
    fun ⟨I, off, line, hC, hoff, hl⟩ ↦ ⟨I, off, line, hC, fun q hq ↦ ⟨fun ⟨b, hb, hin⟩ ↦ (hoff q hq).1 ⟨b,
      (List.mem_append.1 hb).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _ (hs b hb), hin⟩, (hoff q hq).2⟩, hl⟩
  inTask := h.inTask
  clear := h.clear
  links := h.links
  threads := h.threads

/-- The call's own writes. -/
theorem PoolAt.write (h : PoolAt c σ tb lv d) (hL : Layout c) (so : Sofar c σ lv tb d) (so' : Sofar c σ lv tb d') {W : BitVec 64 → Prop}
    (hW : ∀ p, W p → Wable c lv p) (hWm : ∀ p, W p → ¬ InRange c.ma WalkMem.memBytes p) (hso : SameOutside d d' W) (hk : Kept d d')
    (hw : WordAt d' (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat) :
    PoolAt c σ tb lv d' :=
  h.step hL so (.of_write hW hso hk) so' (fun b hb _ hq ↦ .inr (.inr ⟨b, hb, hq⟩)) (fun _ hq ↦ .inl hq) hw (.of_same fun q hq ↦ hso q fun h ↦ hWm q h hq)

/-- **A walk's leaf** whose writes leave the frame's word `64` (`lim`, in the template's offsets). -/
theorem PoolAt.leaf {lim : List (Nat × Nat × Nat)} (h : PoolAt c σ tb lv d) (hL : Layout c) (so : Sofar c σ lv tb d)
    (hl : Prep.Leaf c σ lv tb lim d d') (hlim : (lim.all fun q ↦ decide (q.2.2 ≤ 72 ∨ 80 ≤ q.2.1)) = true) : PoolAt c σ tb lv d' := by
  refine h.step hL so (rs := [])
    { sub := fun _ hb ↦ absurd hb List.not_mem_nil
      kept := fun q _ hm ↦ hl.kept q hm
      own := fun _ ho ↦ .inl ho
      same := fun q hq ↦ hl.out q fun hs ↦ hq (.inr (.inr (.inl hs)))
      live := fun _ hb _ ↦ hb
      new := fun _ hb hn ↦ absurd hb hn
      threads := ⟨rfl, rfl⟩ } hl.sofar (fun b hb _ hq ↦ .inr (.inr ⟨b, hb, hq⟩)) (fun _ hq ↦ .inl hq) (h.inTask.of_agree fun i hi ↦ ?_)
      (.of_same fun q hq ↦ hl.out q (so.mem_byte hL hq).1.2)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine hl.frame (64 + i) (by omega) fun q hq ↦ ?_
  have := of_decide_eq_true (List.all_eq_true.1 hlim q hq)
  omega

/-- **A call into the runtime** that hands out the blocks `nb` and takes none (`Sofar.call`'s hypotheses). -/
theorem PoolAt.call {m m' : MachineData} {nb : List Region} (h : PoolAt c σ tb lv m.dmem) (hL : Layout c) (so : Sofar c σ lv tb m.dmem)
    (so' : Sofar c σ' (nb ++ lv) tb m'.dmem) {S' : Nat} {G : BitVec 64 → Prop}
    (hsc : ∀ p, scratch m S' p → scratch c.m0 (c.S + segRunFrame) p) (hG : ∀ p, G p → Wable c lv p)
    (hGm : ∀ p, G p → ¬ InRange c.ma WalkMem.memBytes p) (hpost : RtPost c.rt S' σ σ' G m m')
    (hgift : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone) (hnb : ∀ b ∈ nb, Handed S' σ σ' (fun _ ↦ False) m m' b.1 b.2)
    (hlive : ∀ x, x ∈ σ'.live ↔ x ∈ nb ∨ x ∈ σ.live)
    (hw : WordAt m'.dmem (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat) :
    PoolAt c σ' tb (nb ++ lv) m'.dmem :=
  have H := SiteStep.of_call (tb := tb) hsc hG hpost hgift hnb hlive
  h.step hL so H.1 so' H.2 (fun _ hq ↦ .inl hq) hw (.of_same fun q hq ↦ hpost.2.2.2.1 q fun hc ↦ by
    have hs := (so.mem_byte hL hq).1
    rcases hc with hc | hc | hc | hc
    · exact hs.1.1 hc
    · exact hs.2 (scratchRet_of_scratch (hsc q hc))
    · exact hGm q hc hq
    · exact isSome_isNone hs.1.2 hc)

/-- **An allocation** (`Sofar.alloc`'s hypotheses): a block handed out joins the call's. -/
theorem PoolAt.alloc {m m' : MachineData} (h : PoolAt c σ tb lv m.dmem) (hL : Layout c) (so : Sofar c σ lv tb m.dmem) {S' : Nat}
    (hsc : ∀ p, scratch m S' p → scratch c.m0 (c.S + segRunFrame) p) {q : BitVec 64} {n : Nat} {al : BitVec 64 → Prop}
    (ha : Allocated c.rt S' σ σ' m m' q n al Host.refuses)
    (hw : WordAt m'.dmem (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat) :
    (q = 0 → Sofar c σ' lv tb m'.dmem → PoolAt c σ' tb lv m'.dmem) ∧
      (q ≠ 0 → Sofar c σ' ((q, n) :: lv) tb m'.dmem → PoolAt c σ' tb ((q, n) :: lv) m'.dmem) := by
  obtain ⟨hpost, hcase, -⟩ := ha
  have hgift : ∀ x, σ'.own x → σ.own x ∨ (m.dmem.get? x).isNone := fun x hx ↦
    (hpost.2.2.2.2.1 x hx).elim .inl fun h' ↦ h'.elim .inr False.elim
  refine ⟨fun h0 so' ↦ ?_, fun h0 so' ↦ ?_⟩
  · have hl := (hcase.resolve_right fun h1 ↦ h1.1 h0).2
    exact h.call hL so (nb := []) so' hsc (fun _ hg ↦ False.elim hg) (fun _ hg ↦ False.elim hg) hpost hgift (fun b hb ↦ absurd hb List.not_mem_nil)
      (fun x ↦ by rw [hl]; simp) hw
  · obtain ⟨-, hH, -, hl⟩ := hcase.resolve_left fun h1 ↦ h0 h1.1
    exact h.call hL so (nb := [(q, n)]) so' hsc (fun _ hg ↦ False.elim hg) (fun _ hg ↦ False.elim hg) hpost hgift
      (fun b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact hH) (fun x ↦ by rw [hl]; simp) hw

/-- **Frees of the call's own blocks `bs`** (`Sofar.frees`' hypotheses). -/
theorem PoolAt.frees {bs : List Region} (h : PoolAt c σ tb lv d) (hL : Layout c) (so : Sofar c σ lv tb d) (so' : Sofar c σ' lv' tb d')
    (hb : ∀ b ∈ bs, b ∈ lv) (hlv : ∀ x ∈ lv', x ∈ lv)
    (hf : KeccakGkr.Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRegions bs) (c.virt d) (c.virt d')) (hlive : LiveSwap σ σ' bs [])
    (hw : WordAt d' (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat) :
    PoolAt c σ' tb lv' d' :=
  h.step hL so (.of_frees hb hf hlive) so' (fun b hb _ hq ↦ .inr (.inr ⟨b, hlv b hb, hq⟩)) (fun _ hq ↦ .inl hq) hw
    (.of_same fun _ hq ↦ have ⟨hs, hn⟩ := so.mem_byte hL hq
      hf.get_eq hs.1.1 (fun h ↦ hs.2 (scratchRet_of_scratch h)) (fun ⟨b, hb', hin⟩ ↦ hn b (hb b hb') hin) hs.1.2)

/-- **A call that swaps the blocks `bl` for `nb` and may build `TABLE`** (`Sofar.swapT`'s hypotheses). -/
theorem PoolAt.swapT {bl own nb : List Region} {m m' : MachineData} (h : PoolAt c σ tb (bl ++ own) m.dmem) (hL : Layout c)
    (so : Sofar c σ (bl ++ own) tb m.dmem) (so' : Sofar c σ' (own ++ nb) tb' m'.dmem) {S' : Nat} {G : BitVec 64 → Prop}
    (hsc : ∀ p, scratch m S' p → scratch c.m0 (c.S + segRunFrame) p) (hG : ∀ p, G p → Wable c (bl ++ own) p ∨ TableMem tb' p)
    (hstep : TableStep tb tb') (hpost : RtPostRel c.rt S' σ σ' G (InRegions bl) m m')
    (hgift : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions bl p)
    (hnew : ∀ b ∈ nb ++ tableNew tb tb', b ∈ bl ∨ Handed S' σ σ' (InRegions bl) m m' b.1 b.2)
    (hswap : LiveSwap σ σ' bl (nb ++ tableNew tb tb'))
    (hw : WordAt m'.dmem (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat) (hk : WalkMem.LinksKept c.ma m.dmem m'.dmem) :
    PoolAt c σ' tb' (own ++ nb) m'.dmem :=
  have H := SiteStep.of_swapT (own := own) hsc hG hstep hpost hgift hnew hswap
  h.step hL so H.1 so' H.2.1 H.2.2 hw hk

end

end ProverX64V3Clmul.Execute.SegRun.Top
