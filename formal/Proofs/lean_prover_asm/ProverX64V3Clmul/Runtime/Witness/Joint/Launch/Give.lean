import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Again
import ProverX64V3Clmul.Runtime.Witness.Joint.Grants
import ProverX64V3Clmul.Execute.SegRun.Top.PoolStart
import ProverX64V3Clmul.Execute.SegRun.Top.ColdMove
import ProverAsm.Witness.FullHeap
import ProverAsm.Contract.Prove.PoolStays
import ProverAsm.Heavy

/-!
# Blocks given out in a call of `segments::run`, and the pool at the call made again

A state inside the call is built, not reached: the contracts let each allocation fail.

- `give`: the facts of the call (`Sofar`) after the library gave out the blocks `bl` (`Granted`), and the step that the pool takes (`SiteStep`);
- `granted_full`: after such blocks the rest of the heap is given out, to no block that is live;
- `Carried`: a fact on the pool that stays over each such step; `Warm`, `Cold`: the facts with the pool set up and with no pool (`warm_carried`, `cold_carried`);
- `SiteFor`: the pool that is set up, at a point of a call, for the calling thread and with what its dispatches write;
- **`AgainOk.site`**: the pool at the call made again; `AgainOk.readsOff`: that call's writes stay off its reads.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.SegRun.Top
open LeanVM.Semantics (LeanIsaProgram)

section
variable [Host] {c : SegRun.Top.Ctx} {σ σ' : RtState} {lv bl : List Region} {tb : Option GPowHdr} {d d' : DataMem} {h : Nat}

omit [Host] in
/-- The return slot is on the call's stack. -/
private theorem slot_stack {m : MachineData} {N : Nat} {q : BitVec 64} (hN : N ≤ (rspOf m).toNat) (hq : scratchRet m 0 q) : scratchRet m N q := by
  unfold scratchRet InRange at *
  have e : q - (rspOf m - BitVec.ofNat 64 N) = (q - (rspOf m - BitVec.ofNat 64 0)) + BitVec.ofNat 64 N := by bv_omega
  have := (rspOf m).isLt
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show N < 2 ^ 64 by omega)]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- **The library gives out the blocks `bl`.** -/
theorem give (so : Sofar c σ lv tb d) (ht : DlogTableAt c.σ0 c.m0.dmem c.tb0) (G : Granted σ σ' d d' h bl) (hi : c.rt.Inv σ' d') :
    Sofar c σ' (bl ++ lv) tb d' ∧ SiteStep c σ tb lv [] d σ' d' ∧ ∀ b ∈ bl ++ lv, ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone ∨ InRegions lv q := by
  have hpost : RtPost c.rt 0 σ σ' (fun _ ↦ False) (c.virt d) (c.virt d') :=
    ⟨⟨fun _ _ ↦ rfl, fun q _ hq ↦ G.kept q hq⟩, hi, G.apart, fun q hq ↦ G.same q fun h ↦ hq (.inl h), fun q hq ↦ .inl (G.own q hq), G.got, G.threads⟩
  have hsc : ∀ p, scratch (c.virt d) 0 p → scratch c.m0 (c.S + segRunFrame) p := fun _ hp ↦ absurd hp (Nat.not_lt_zero _)
  have hgift : ∀ p, σ'.own p → σ.own p ∨ ((c.virt d).dmem.get? p).isNone := fun q hq ↦ .inl (G.own q hq)
  have hnb : ∀ b ∈ bl, Handed 0 σ σ' (fun _ ↦ False) (c.virt d) (c.virt d') b.1 b.2 := fun b hb ↦ by
    have hl := (G.live b).2 (.inl hb)
    have hm := G.apart.2.2 b hl
    exact ⟨hm.1, hm.2.1, fun i hi ↦ ⟨.inl (G.from' b hb i hi), G.apart.1 b hl i hi, fun hs ↦ so.rtPre.2.2.2.1 _ (slot_stack so.rtPre.1.1 hs) (G.from' b hb i hi)⟩⟩
  have hlive : ∀ x, x ∈ σ'.live ↔ x ∈ bl ∨ x ∈ σ.live := G.live
  have H := SiteStep.of_call (tb := tb) (lv := lv) hsc (fun _ h ↦ h.elim) hpost hgift hnb hlive
  exact ⟨so.call rfl hsc (fun _ h ↦ h.elim) (so.table _ ht).1 hpost hgift (fun q _ hn ↦ by
    show (d'.get? q).isNone
    rw [G.unm q hn]
    exact hn) hnb hlive, H.1, H.2⟩

/-- **The pool that is set up, at a point of the call `c`**: its place, the calling thread, and what its dispatches write. -/
def SiteFor (c : SegRun.Top.Ctx) (σ : RtState) (tb : Option GPowHdr) (lv : List Region) (d : DataMem) (P : PoolPlace) (l : Nat → BitVec 64 × Nat) : Prop :=
  PoolSite c P σ l tb lv d ∧ P.tbs 0 = c.σ0.tls 0 ∧ PoolHeld c P σ l d

/-- It stays over such a step. -/
theorem SiteFor.step {lv' : List Region} {P : PoolPlace} {l : Nat → BitVec 64 × Nat} (A : SiteFor c σ tb lv d P l) (hL : Layout c) (so : Sofar c σ lv tb d) (H : SiteStep c σ tb lv [] d σ' d')
    (so' : Sofar c σ' lv' tb d') (hlv : ∀ b ∈ lv', ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone ∨ InRegions lv q) : SiteFor c σ' tb lv' d' P l :=
  ⟨A.1.step so H so' hL.objs_noWrap hlv fun _ hq ↦ .inl hq, A.2.1, A.2.2.step A.1 so H⟩

/-- `IN_TASK` stays clear over such a step. -/
theorem SiteFor.clear {P : PoolPlace} {l : Nat → BitVec 64 × Nat} (A : SiteFor c σ tb lv d P l) (so : Sofar c σ lv tb d) (H : SiteStep c σ tb lv [] d σ' d') (h : WordAt d (itOf c) 1 0) : WordAt d' (itOf c) 1 0 := by
  have e : itOf c = (site c P σ l d).it := by
    show c.σ0.tls 0 + _ = P.tbs 0 + _
    rw [A.2.1]
  rw [e] at h ⊢
  refine h.of_agree fun i hi ↦ ?_
  obtain rfl : i = 0 := by omega
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact (H.needed A.1 so (.inl (.inr (.inl (ProverAsm.Runtime.BarFix.self _))))).1

/-- A quiet byte stays quiet over such a step. -/
theorem SiteFor.quiet {P : PoolPlace} {l : Nat → BitVec 64 × Nat} {q : BitVec 64} (A : SiteFor c σ tb lv d P l) (so : Sofar c σ lv tb d) (H : SiteStep c σ tb lv [] d σ' d') (h : Quiet (site c P σ l d) q) :
    Quiet (site c P σ' l d') q := ⟨H.still A.1 so h.1 fun ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil, h.2⟩

/-- The own writes of the call. -/
theorem SiteFor.write {P : PoolPlace} {l : Nat → BitVec 64 × Nat} (A : SiteFor c σ tb lv d P l) (hL : Layout c) (so : Sofar c σ lv tb d) (so' : Sofar c σ lv tb d') {W : BitVec 64 → Prop}
    (hW : ∀ p, W p → Wable c lv p) (hso : SameOutside d d' W) (hk : Kept d d') : SiteFor c σ tb lv d' P l :=
  A.step hL so (.of_write hW hso hk) so' fun b hb _ hq ↦ .inr (.inr ⟨b, hb, hq⟩)

/-! ## The facts on the pool over the steps -/

/-- **`Q` stays over each step of the call `c`** that changes only what the call may write, `TABLE` at its place. -/
def Carried (c : SegRun.Top.Ctx) (Q : RtState → List Region → DataMem → Prop) : Prop :=
  ∀ {σ σ' : RtState} {lv lv' : List Region} {d d' : DataMem}, Q σ lv d → Sofar c σ lv c.tb0 d → SiteStep c σ c.tb0 lv [] d σ' d' → Sofar c σ' lv' c.tb0 d' →
    (∀ b ∈ lv', ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone ∨ InRegions lv q) → Q σ' lv' d'

section
variable {Q : RtState → List Region → DataMem → Prop} {lv' : List Region}

theorem Carried.write (K : Carried c Q) (h : Q σ lv d) (so : Sofar c σ lv c.tb0 d) (so' : Sofar c σ lv c.tb0 d') {W : BitVec 64 → Prop} (hW : ∀ p, W p → Wable c lv p) (hso : SameOutside d d' W) (hk : Kept d d') :
    Q σ lv d' := K h so (.of_write hW hso hk) so' fun b hb _ hq ↦ .inr (.inr ⟨b, hb, hq⟩)

theorem Carried.perm (K : Carried c Q) (h : Q σ lv d) (so : Sofar c σ lv c.tb0 d) (so' : Sofar c σ lv' c.tb0 d) (hp : ∀ b ∈ lv', b ∈ lv) : Q σ lv' d :=
  K h so (.of_write (W := fun _ ↦ False) (fun _ h ↦ h.elim) (fun _ _ ↦ rfl) fun _ h ↦ h) so' fun b hb _ hq ↦ .inr (.inr ⟨b, hp b hb, hq⟩)

end

/-- **The pool is set up**, no job of the calling thread runs, and no dispatch reads or writes the bytes `Z` but by its job. -/
structure Warm (c : SegRun.Top.Ctx) (P : PoolPlace) (l : Nat → BitVec 64 × Nat) (Z : BitVec 64 → Prop) (σ : RtState) (lv : List Region) (d : DataMem) : Prop where
  site : SiteFor c σ c.tb0 lv d P l
  clear : WordAt d (itOf c) 1 0
  quiet : ∀ q, Z q → Quiet (SegRun.Top.site c P σ l d) q

theorem warm_carried {P : PoolPlace} {l : Nat → BitVec 64 × Nat} {Z : BitVec 64 → Prop} (hL : Layout c) : Carried c (Warm c P l Z) := fun h so H so' hlv ↦
  ⟨h.site.step hL so H so' hlv, h.site.clear so H h.clear, fun q hq ↦ h.site.quiet so H (h.quiet q hq)⟩

/-- **No pool is set up**, for the image `I` and the dispatcher's scratch line `line`, no job of the calling thread runs, and std has given out no thread id. -/
structure Cold (c : SegRun.Top.Ctx) (I : ProverAsm.Contract.Prove.EntryImage.Image) (off : Nat) (line : BitVec 64 × Nat) (σ : RtState) (lv : List Region) (d : DataMem) : Prop where
  site : ColdSite I c σ (c.σ0.tls 0) off line d
  away : ColdOff I c (c.σ0.tls 0) line c.tb0 lv
  clear : WordAt d (itOf c) 1 0
  ids : WordAt d (addrOf ProverAsm.Runtime.X64.PoolInit.threadIdCounterLabel) 8 0

theorem cold_carried {I : ProverAsm.Contract.Prove.EntryImage.Image} {off : Nat} {line : BitVec 64 × Nat} (hL : Layout c) : Carried c (Cold c I off line) := fun {σ σ' lv lv' d d'} h so H so' hlv ↦ by
  obtain ⟨h1, h2⟩ := h.site.step h.away H so' hlv hL.hole fun _ hq ↦ .inl hq
  have keep : ∀ {q}, ColdByte I (c.σ0.tls 0) line q → d'.get? q = d.get? q := fun {q} hB ↦ H.same _ fun h' ↦ by
    obtain ⟨g1, g2, g3⟩ := h.site.byte hB
    rcases h' with h' | h' | h' | h' | h'
    · exact g2 h'
    · rw [Option.isNone_iff_eq_none.1 h'] at g1
      cases g1
    · exact g3 h'
    · exact (h.away _ hB).1 h'
    · exact (h.away _ hB).2 h'
  have cnt : ((.static (ProverAsm.Runtime.X64.PoolInit.threadIdCounterLabel, 8)) : ProverAsm.Contract.Prove.EntryImage.Obj) ∈ ProverAsm.Contract.Prove.EntryImage.setupObjs := by decide +kernel
  exact ⟨h1, h2, h.clear.of_agree fun i hi ↦ keep (.inl ⟨_, h.site.it_region, ProverAsm.Runtime.inRange_add hi⟩),
    h.ids.of_agree fun i hi ↦ keep (.inl ⟨_, ProverAsm.Contract.Prove.EntryImage.Obj.region (ProverAsm.Contract.Prove.EntryImage.setupObj_in h.site.sub cnt), ProverAsm.Runtime.inRange_add hi⟩)⟩

omit [Host] in
/-- **The rest of the heap is given out** after the blocks `bl`, to no live block: the heap ends at its last byte. -/
theorem granted_full [Kraken.Labels] {r r' : RtState} (G : Granted r r' d d' h bl) (h1 : r'.tls 1 = 0) (hh : h ≤ 0x1fffffe0) : ∃ r'' d'', Granted r r'' d d'' 536870912 bl := by
  obtain ⟨own', d'', a1, -, a3, a4, a5, a6⟩ := ProverAsm.Witness.StopRun.heap_full_out G.inv h1 hh
  refine ⟨_, d'', {
    inv := a1
    apart := ⟨fun b hb i hi ho ↦ G.apart.1 b hb i hi (a3 _ ho), G.apart.2.1, fun b hb ↦ ⟨fun i hi ↦ a5 _ ((G.apart.2.2 b hb).1 i hi), (G.apart.2.2 b hb).2⟩⟩
    got := ⟨fun l hl ↦ ⟨(G.got.1 l hl).1.of_agree fun i hi ↦ a4 _ ((G.got.1 l hl).2.2 i hi), (G.got.1 l hl).2.1, fun i hi ho ↦ (G.got.1 l hl).2.2 i hi (a3 _ ho)⟩, G.got.2⟩
    live := G.live
    own := fun p hp ↦ G.own p (a3 p hp)
    from' := G.from'
    same := fun p hp ↦ (a4 p fun h ↦ hp (G.own p h)).trans (G.same p hp)
    kept := fun p hp ↦ a5 p (G.kept p hp)
    unm := fun p hp ↦ ?_
    threads := ⟨G.threads.1, G.threads.2⟩ }⟩
  have hn : (d'.get? p).isNone := by rw [G.unm p hp]; exact hp
  have no : (d'.get? p).isSome → False := fun h ↦ by rw [Option.isNone_iff_eq_none.1 hn] at h; cases h
  refine (a6 p (fun ⟨h1, h2⟩ ↦ no ?_) fun ⟨h1, h2⟩ ↦ no ?_).trans (G.unm p hp)
  · have e : LibcWitness.bumpW + BitVec.ofNat 64 (p.toNat - 0x10000000) = p := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, show LibcWitness.bumpW.toNat = 0x10000000 from rfl, BitVec.toNat_ofNat]
      omega)
    have := G.inv.bump.1 (p.toNat - 0x10000000) (by omega)
    rwa [e] at this
  · have hE : LibcWitness.heapEnd = 0x20000000 := rfl
    exact (G.inv.free p (by omega) (by omega)).2

end

section
variable [Host] {c : SegRun.Top.Ctx} {K : MemWalkKit} {pl : BitVec 64} {plan : Plan} {prog : LeanIsaProgram} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {σ : RtState}
  {xb pb nb : List Region} {d : DataMem} {P : PoolPlace} {l : Nat → BitVec 64 × Nat}

namespace AgainOk
variable (A : AgainOk c (EnvW c) K pl plan prog x es σ xb pb nb d)
include A

/-- **The pool at the new call**, whose dispatches may write what those of `c` may. -/
theorem site (S : SiteFor c σ c.tb0 (xb ++ c.bl0) d P l) : SiteFor (again c (EnvW c) K pl plan prog x es σ nb d) σ c.tb0 nb d P l := by
  obtain ⟨S, h0, hh⟩ := S
  have C := S.ctx
  exact ⟨{
    ctx := {
      stack := ⟨C.stack.frame, C.stack.align, C.stack.sd, C.stack.low⟩
      rtp := C.rtp
      scr := C.scr
      ex := fun hT ↦ let ⟨vt, E⟩ := C.ex hT; ⟨vt, ⟨E.rt, E.ready, E.shared, E.scr, E.given, E.ro, E.vt⟩⟩
      topo := C.topo
      cellW := C.cellW
      topoNw := C.topoNw
      poolNw := C.poolNw
      panicNw := C.panicNw
      tlt := C.tlt
      itM := C.itM
      itOff := C.itOff
      itStk := C.itStk
      stat := fun hq ↦ let H := C.stat hq; ⟨H.m, H.off, H.stk, H.it, H.pool⟩
      ro := fun hT _ hq ↦ let H := C.ro hT hq; ⟨H.m, H.off, H.stk, H.it, H.pool⟩ }
    ready := S.ready
    image := S.image
    objs := fun q hq ↦ let H := S.objs q hq; ⟨⟨H.1.m, H.1.off, H.1.stk, H.1.it, H.1.pool⟩, H.2⟩
    ro := fun q hq ↦ let H := S.ro q hq; ⟨⟨H.1.m, H.1.off, H.1.stk, H.1.it, H.1.pool⟩, H.2⟩
    blks := fun b hb ↦ S.blks b (List.mem_append_left _ (A.objsIn b hb).1)
    table := fun q hq ↦ let H := S.table q hq; ⟨⟨H.1.m, H.1.off, H.1.stk, H.1.it, H.1.pool⟩, H.2⟩ }, h0.trans (congrFun A.so.threads.1 0).symm, hh.fit, fun q hq ↦ .inl (hh.wr q hq), fun hT ↦ .inl (ProverAsm.Contract.Prove.EntryImage.PoolWords.of_ready S.ready hT)⟩

/-- **No pool at the new call.** -/
theorem cold {I : ProverAsm.Contract.Prove.EntryImage.Image} {off : Nat} {line : BitVec 64 × Nat} (S : Cold c I off line σ (xb ++ c.bl0) d) : Cold (again c (EnvW c) K pl plan prog x es σ nb d) I off line σ nb d := by
  obtain ⟨S, hoff, hc, hn⟩ := S
  have e : c.σ0.tls 0 = σ.tls 0 := (congrFun A.so.threads.1 0).symm
  have e' : itOf c = itOf (again c (EnvW c) K pl plan prog x es σ nb d) := congrArg (· + addrOf inTaskDtpoffLabel) e
  rw [e] at S hoff
  rw [e'] at hc
  exact ⟨{
    cold :=
      let C := S.cold
      ⟨C.run, C.once, C.std, C.worker, C.threads, C.scratch, C.panic, C.random, C.file, ⟨C.loader.got, C.loader.weak, C.loader.tls, C.loader.scratch, C.loader.cxa⟩, C.image, C.hole⟩
    link := S.link
    sub := S.sub
    topo := S.topo
    two := S.two
    lt := S.lt
    rt := S.rt
    stk := S.stk }, fun q hq ↦ ⟨fun ⟨r, hr, hin⟩ ↦ (hoff q hq).1 ⟨r, (List.mem_append.1 hr).elim (List.mem_append_left _) fun hr ↦ List.mem_append_right _ (List.mem_append_left _ (A.objsIn r hr).1), hin⟩, (hoff q hq).2⟩, hc, hn⟩

/-- **The new call's writes stay off what it reads of the pool.** -/
theorem readsOff (hr : ReadsOff c) : ReadsOff (again c (EnvW c) K pl plan prog x es σ nb d) := by
  obtain ⟨W0, hE⟩ := A.topo
  intro m q hq hx
  have hq' : c.E.reads (c.virt d) q := by rw [hE]; exact hq
  have h1 := A.so.reads q hq'
  rcases hx with hx | hx | hx | ⟨b, hb, hx⟩
  · exact hr _ q hq' hx
  · exact h1.1 hx
  · exact SegRun.Top.not_none h1.2.2 hx
  · exact (A.so.fresh b (List.mem_append_left _ (A.objsIn b hb).1)).2.2.2 q hq' hx

end AgainOk

/-- The calling thread's `IN_TASK` and the pool's state give the rest that `segments::run` asks of the pool. -/
theorem SiteFor.rest {lv : List Region} {tb : Option GPowHdr} (S : SiteFor c σ tb lv d P l) (hit : WordAt d (itOf c) 1 0) (hl : LinksStatic d c.ma) (hT : c.threads < 2 ^ 64) :
    PoolRest c σ tb lv d := ⟨fun _ ↦ .inl ⟨P, l, S⟩, fun _ ↦ hit, fun _ ↦ hl, hT⟩

end

#guard_axioms give
#guard_axioms AgainOk.site
#guard_axioms AgainOk.cold
#guard_axioms cold_carried
#guard_axioms granted_full
#guard_axioms AgainOk.readsOff

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
