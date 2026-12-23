module

public import ProverX64V3Clmul.Execute.SegWalk.Locals
public import ProverX64V3Clmul.Execute.SegWalk.Step
public import ProverX64V3Clmul.Execute.SegWalk.Callees

/-!
# A hint handler of `walk::<Segment>` (x86-64): its contract's shape

A hint handler runs from its entry (the hint loop's jump table `.LJTI520_0`) to the hint loop's
next hint (`.LBB520_30`, directive 250) or to the error exit, on the segment's machine. Its
contract is stated at its own entry, not at `walk::<Segment>`'s: the loop's cuts (`At2` over the
walk's entry) give it by `At2.ofPieceG` (`Tramp/Run/Kit.lean`), the regions the same and the loop's
words carried, since the handler writes only its own ranges of the frame (`HandlerNext.keep`).

- `HCtx`: what is fixed at the handler's entry `m0`: the runtime, the segment's machine, the loop's
  RSP `R`, the hint at `q`, the loop's `fp`, program and pc.
- `HintOk`: the hint's 40 bytes, read-only data apart from what the handler writes.
- `HandlerPre`: RSP `R`, RDI the hint (also at `32(%rsp)`), R14D its stream id, R10 the
  segment; the machine on the segment (`SegOn`, with
  `S + 8` bytes of stack: a callee runs at `R - 8` with `S`); the loop's locals (`HintLocals`) and
  frame (`FrameOk`); the program's sites by their bytes (for `ExecError::new`), which a step keeps.
- `HandlerNext`: at the next hint, RSP `R`, the callee-saved registers and the direction flag
  kept, the frame changed only in the handler's ranges `fw`, and the machine stepped to `s'`
  (`SegStep`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

@[expose] public section

/-- An `RHint`'s bytes. -/
abbrev hintBytes : Nat := 40

/-- **A hint handler's entry**: the runtime `rt` at `σ` with `S` bytes of stack for its callees,
the machine `s` on the segment at `sa` (its tables `h`, pages `pg` at `pgt`, g-power table at
`ga`, `TABLE` `tb`), the loop's RSP `R`, the hint at `q`, `fp`, the program `prog`, the pc, the
machine `m0`. -/
structure HCtx where
  rt : Runtime
  S : Nat
  σ : RtState
  sa : BitVec 64
  h : SegHdrs
  s : SegMem GPow
  pg : Nat → BitVec 64
  pgt : BitVec 64
  ga : BitVec 64
  n : Nat
  gh : GPowHdr
  tb : Option GPowHdr
  R : BitVec 64
  q : BitVec 64
  fp : Nat
  prog : Nat
  pc : Nat
  /-- The hint's stream id (`plan.streams[first + i]`, R14D at the dispatch). -/
  sid : Nat
  m0 : MachineData

/-- The segment's machine's regions. -/
abbrev HCtx.regs (c : HCtx) : List Region :=
  segRegions c.sa c.ga c.pgt c.n c.pg c.h c.gh c.s.mem.g

/-- The stack of the handler's callees and their return slot, below the frame. -/
def HCtx.below (c : HCtx) : BitVec 64 → Prop := InRange (c.R - 8#64 - BitVec.ofNat 64 c.S) c.S

/-- **The hint's 40 bytes**: data memory that does not wrap, not the runtime's, apart from the
frame, the segment, its pages and blocks, `TABLE`, its blocks and the stack. The hint is only
read, so it needs to be apart only from what a handler writes: not from the read-only g-power
table and its blocks, the page table, the static empty groups or a GOT slot (the loop's `Held`
does not give those). A handler that writes through such a region takes that apartness from its
own precondition. -/
structure HintOk [Kraken.Labels] (c : HCtx) : Prop where
  mapped : Mapped c.m0.dmem c.q hintBytes
  noWrap : NoWrap c.q hintBytes
  notOwned : NotOwned c.σ [(c.q, hintBytes)]
  frame : Apart c.q hintBytes (frameReg c.R).1 (frameReg c.R).2
  seg : ∀ r ∈ (c.sa, segBytes) :: pageRegs c.pg c.n ++ c.h.blocks, Apart c.q hintBytes r.1 r.2
  table : OffTable c.tb [(c.q, hintBytes)]
  stack : Apart c.q hintBytes (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16)

/-- **The frame of a handler's piece** at its entry `c.m0`: RSP `R`, the machine on the segment,
the loop's frame, the lookups apart from `TABLE`. The frame's lemmas (`FrameAddress/Setup.lean`,
`Call.lean`) need only this, so they serve a piece entered after the handler's own entry. -/
structure HFrame [Kraken.Labels] (c : HCtx) : Prop where
  rsp : rspOf c.m0 = c.R
  on : SegOn c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.m0
  align : c.R.toNat % 16 = 0
  frame : FrameOk c.σ c.m0.dmem c.R c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
  /-- The lookups apart from `TABLE` and its blocks, which `bounded_dlog` may write. -/
  lookupsOff : ∀ l ∈ lookupLabels, OffTable c.tb [(addrOf l, 16)]

/-- What a handler may write beside the segment's machine and `TABLE`: its callees' stack and the
frame. -/
def HCtx.W (c : HCtx) (p : BitVec 64) : Prop :=
  scratchRet c.m0 (c.S + 8) p ∨ InRange (frameReg c.R).1 (frameReg c.R).2 p

/-- Two words read at the same address are the same. -/
theorem wordAt_val_eq {d : DataMem} {a : BitVec 64} {n v v' : Nat} (h : WordAt d a n v)
    (h' : WordAt d a n v') : v = v' :=
  h.2.symm.trans h'.2

/-- A byte of the sites' header (the 40 bytes from `p + 32`) by its offset from `p`. -/
theorem sites_hdr_off (p : BitVec 64) {k o j : Nat} (hk : k = 32 + o) :
    p + BitVec.ofNat 64 k + BitVec.ofNat 64 j = p + 32#64 + BitVec.ofNat 64 (o + j) := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, hk,
    Nat.add_assoc]

/-- **The program's sites' bytes are data memory.** -/
theorem SitesAt.foot_mapped {d : DataMem} {p : BitVec 64} (hs : SitesAt d p) {q : BitVec 64}
    (hq : sitesFoot d p q) : (d.get? q).isSome := by
  obtain ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, hmh, -, hmf, -, hml, -, hn⟩ := hs
  rcases hq with ⟨j, hj, rfl⟩ | ⟨fp', fl', lp', ll', hfp', hfl', hlp', hll', hq⟩
  · exact hmh j hj
  obtain rfl := wordAt_val_eq hfp' hfp
  obtain rfl := wordAt_val_eq hfl' hfl
  obtain rfl := wordAt_val_eq hlp' hlp
  obtain rfl := wordAt_val_eq hll' hll
  rcases hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨sp, sl, hsp, hsl, j, hj, rfl⟩⟩
  · exact hmf j hj
  · exact hml j hj
  · obtain ⟨sp, sl, hsp, -, -, -, -⟩ := hn i hi
    exact hsp.1 j hj
  · obtain ⟨sp, sl, -, hsl, -, -, -⟩ := hn i hi
    exact hsl.1 j hj
  · obtain ⟨sp', sl', hsp', hsl', -, hm, -⟩ := hn i hi
    obtain rfl := wordAt_val_eq hsp hsp'
    obtain rfl := wordAt_val_eq hsl hsl'
    exact hm j hj

/-- **The program's sites hold in every memory that agrees on their bytes.** -/
theorem SitesAt.of_foot {d d' : DataMem} {p : BitVec 64} (hs : SitesAt d p)
    (he : ∀ q, sitesFoot d p q → d'.get? q = d.get? q) : SitesAt d' p := by
  obtain ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, hmh, hnh, hmf, hnf, hml, hnl, hn⟩ := hs
  have hdr : ∀ {o : Nat}, o + 8 ≤ 40 → ∀ j < 8,
      d'.get? (p + BitVec.ofNat 64 (32 + o) + BitVec.ofNat 64 j) =
        d.get? (p + BitVec.ofNat 64 (32 + o) + BitVec.ofNat 64 j) :=
    fun ho j hj ↦ by rw [sites_hdr_off p rfl]; exact he _ (.inl ⟨_, by omega, rfl⟩)
  have foot : ∀ {q}, ((∃ j < 32 * fl, q = BitVec.ofNat 64 fp + BitVec.ofNat 64 j) ∨
      (∃ j < 4 * ll, q = BitVec.ofNat 64 lp + BitVec.ofNat 64 j) ∨
      ∃ i < fl, (∃ j < 8, q = BitVec.ofNat 64 (fp + 32 * i + 8) + BitVec.ofNat 64 j) ∨
        (∃ j < 8, q = BitVec.ofNat 64 (fp + 32 * i + 16) + BitVec.ofNat 64 j) ∨
        ∃ sp sl : Nat, WordAt d (BitVec.ofNat 64 (fp + 32 * i + 8)) 8 sp ∧
          WordAt d (BitVec.ofNat 64 (fp + 32 * i + 16)) 8 sl ∧
          ∃ j < sl, q = BitVec.ofNat 64 sp + BitVec.ofNat 64 j) → d'.get? q = d.get? q :=
    fun h ↦ he _ (.inr ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, h⟩)
  have mapped : ∀ {a : BitVec 64} {n : Nat}, Mapped d a n →
      (∀ j < n, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      Mapped d' a n :=
    fun hm he j hj ↦ by rw [he j hj]; exact hm j hj
  refine ⟨fp, fl, lp, ll, hfp.of_agree (hdr (o := 0) (by omega)),
    hfl.of_agree (hdr (o := 8) (by omega)), hlp.of_agree (hdr (o := 24) (by omega)),
    hll.of_agree (hdr (o := 32) (by omega)),
    mapped hmh fun j hj ↦ he _ (.inl ⟨j, hj, rfl⟩), hnh,
    mapped hmf fun j hj ↦ foot (.inl ⟨j, hj, rfl⟩), hnf,
    mapped hml fun j hj ↦ foot (.inr (.inl ⟨j, hj, rfl⟩)), hnl, fun i hi ↦ ?_⟩
  obtain ⟨sp, sl, hsp, hsl, hlt, hm, hnw⟩ := hn i hi
  exact ⟨sp, sl, hsp.of_agree fun j hj ↦ foot (.inr (.inr ⟨i, hi, .inl ⟨j, hj, rfl⟩⟩)),
    hsl.of_agree fun j hj ↦ foot (.inr (.inr ⟨i, hi, .inr (.inl ⟨j, hj, rfl⟩)⟩)), hlt,
    mapped hm fun j hj ↦ foot (.inr (.inr ⟨i, hi, .inr (.inr ⟨sp, sl, hsp, hsl, j, hj, rfl⟩)⟩)),
    hnw⟩

/-- **The program's sites' bytes in `d'`** are their bytes in `d`, where memory agrees on these. -/
theorem sitesFoot_of_agree {d d' : DataMem} {p q : BitVec 64}
    (hag : ∀ q, sitesFoot d p q → d'.get? q = d.get? q) (h : sitesFoot d' p q) : sitesFoot d p q := by
  rcases h with h | ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, h⟩
  · exact .inl h
  have back : ∀ {a : BitVec 64} {v : Nat}, WordAt d' a 8 v →
      (∀ j < 8, sitesFoot d p (a + BitVec.ofNat 64 j)) → WordAt d a 8 v := fun hw hf ↦
    hw.of_agree fun j hj ↦ (hag _ (hf j hj)).symm
  have hdr : ∀ {k o : Nat}, k = 32 + o → o + 8 ≤ 40 → ∀ j < 8,
      sitesFoot d p (p + BitVec.ofNat 64 k + BitVec.ofNat 64 j) :=
    fun hk ho j hj ↦ .inl ⟨_, by omega, sites_hdr_off p hk⟩
  have hfp' := back hfp (hdr (o := 0) rfl (by omega))
  have hfl' := back hfl (hdr (o := 8) rfl (by omega))
  have hlp' := back hlp (hdr (o := 24) rfl (by omega))
  have hll' := back hll (hdr (o := 32) rfl (by omega))
  refine .inr ⟨fp, fl, lp, ll, hfp', hfl', hlp', hll', ?_⟩
  rcases h with h | h | ⟨i, hi, h | h | ⟨sp, sl, hsp, hsl, hj⟩⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨i, hi, .inl h⟩)
  · exact .inr (.inr ⟨i, hi, .inr (.inl h)⟩)
  · refine .inr (.inr ⟨i, hi, .inr (.inr ⟨sp, sl, back hsp fun j hj ↦ ?_, back hsl fun j hj ↦ ?_,
      hj⟩)⟩)
    · exact .inr ⟨fp, fl, lp, ll, hfp', hfl', hlp', hll', .inr (.inr ⟨i, hi, .inl ⟨j, hj, rfl⟩⟩)⟩
    · exact .inr ⟨fp, fl, lp, ll, hfp', hfl', hlp', hll',
        .inr (.inr ⟨i, hi, .inr (.inl ⟨j, hj, rfl⟩)⟩)⟩

/-- **The program's sites by their bytes `P`** at `c.m0`: `SitesAt` in every memory that agrees
with `c.m0` on `P`; `P` data memory, not the runtime's, and apart from what a call on the segment
(`SegW`, the segment's blocks among it), `TABLE` and the handler (`c.W`) write, so that a step
keeps it (`SitesFoot.step`). The sites lie in read-only data; `SitesFoot.of_sitesAt` takes
`P := sitesFoot`. -/
structure SitesFoot [Kraken.Labels] (c : HCtx) (P : BitVec 64 → Prop) : Prop where
  sites : ∀ d : DataMem, (∀ p, P p → d.get? p = c.m0.dmem.get? p) →
    SitesAt d (BitVec.ofNat 64 c.prog)
  /-- The sites' bytes (`sitesFoot`) in such memory are among `P`. -/
  foot : ∀ d : DataMem, (∀ p, P p → d.get? p = c.m0.dmem.get? p) →
    ∀ q, sitesFoot d (BitVec.ofNat 64 c.prog) q → P q
  mapped : ∀ p, P p → (c.m0.dmem.get? p).isSome
  notOwned : ∀ p, P p → ¬ c.σ.own p
  seg : ∀ p, P p → ¬ SegW c.sa c.h c.s.seg c.pg c.n p
  table : ∀ p, P p → ¬ TableMem c.tb p
  w : ∀ p, P p → ¬ c.W p

/-- **What a piece of a handler holds at its entry** `c.m0`: `HFrame`, the loop's locals, the
program's sites by their bytes (`SitesFoot`), the strings `ExecError::new` reads. A handler's
entry adds R10 the segment (`HCore`); a piece entered after R10 is clobbered (`Alloc`'s path at
4242, after `GPow::find`) has only this. -/
structure PieceCore [Kraken.Labels] (c : HCtx) : Prop extends HFrame c where
  locals : HintLocals c.m0.dmem c.R c.sa c.fp c.prog c.pc
  sites : ∃ P, SitesFoot c P
  /-- The strings `ExecError::new` reads (`ErrBytesAt`): not wrapping, apart from the callees'
  stack and return slot; none of their bytes the runtime's, the handler's (`c.W`: its callees'
  stack and the frame), the segment's (`SegW`) or `TABLE`'s, so that a step keeps them
  (`PieceCore.errConstsAt_step`). -/
  errConsts : ErrBytesAt c.m0.dmem ∧ ∀ r ∈ errConstRegions, NoWrap r.1 r.2 ∧
    Apart r.1 r.2 (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 8) ∧
    ∀ i < r.2, ¬ c.σ.own (r.1 + BitVec.ofNat 64 i) ∧ ¬ c.W (r.1 + BitVec.ofNat 64 i) ∧
      ¬ SegW c.sa c.h c.s.seg c.pg c.n (r.1 + BitVec.ofNat 64 i) ∧
      ¬ TableMem c.tb (r.1 + BitVec.ofNat 64 i)

/-- **What every handler's precondition holds** at its entry `c.m0`, hint or opcode: a piece's
core (`PieceCore`) and R10 the segment. -/
structure HCore [Kraken.Labels] (c : HCtx) : Prop extends PieceCore c where
  r10 : reg c.m0 .r10 = c.sa

/-- **A hint handler's precondition** at its entry `c.m0`: `HCore`, RDI the hint, the hint's
40 bytes. -/
structure HandlerPre [Kraken.Labels] (c : HCtx) : Prop extends HCore c where
  rdi : reg c.m0 .rdi = c.q
  /-- The dispatch keeps the hint's pointer at `32(%rsp)`. -/
  hintW : WordAt c.m0.dmem (c.R + 32#64) 8 c.q.toNat
  /-- The hint's stream id, R14D. -/
  sidR : ((reg c.m0 .r14).setWidth 32).toNat = c.sid
  hint : HintOk c

/-- **The end of a handler**, at `m`: RSP `R`, the registers `kept` and the direction flag as at
the entry, the frame's bytes outside `fw` as at the entry. Inside the walk the callee-saved
registers are the loop's scratch; a handler keeps those the loop reads after it. -/
structure HandlerEnd (c : HCtx) (fw : BitVec 64 → Prop) (kept : List Reg64) (m : MachineData) :
    Prop where
  rsp : rspOf m = c.R
  saved : ∀ r ∈ kept, reg m r = reg c.m0 r
  df : m.df = false
  keep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw p →
    m.dmem.get? p = c.m0.dmem.get? p

/-- **At the next hint**: the handler's end, the machine stepped to `s'`. -/
structure HandlerNext [Kraken.Labels] (c : HCtx) (fw : BitVec 64 → Prop) (kept : List Reg64)
    (s' : SegMem GPow) (m : MachineData) : Prop extends HandlerEnd c fw kept m where
  step : ∃ σ' h' tb', SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
    σ' h' s' tb' c.m0 m

/-- **At an error exit**: the handler's end; the runtime from `c.σ` to `σ'`, memory changed only
in what a call on the segment writes, `TABLE`'s memory and `c.W`; the machine `s'` held in the
tables `h'`; the segment's blocks swapped for `h'`'s, `TABLE`'s and the error's `eb`, each new one
handed out, none of `eb` the machine's or `TABLE`'s new blocks; the new tables' static empty
groups old ones (`SegStep.empty`); the error `Res eb m` (as `ErrAt` at `192(%rsp)` with its
fault's tag, or partly in registers at an exit that has not stored it). -/
structure ErrOut [Kraken.Labels] (c : HCtx) (fw : BitVec 64 → Prop) (kept : List Reg64)
    (s' : SegMem GPow) (Res : List Region → MachineData → Prop) (m : MachineData) : Prop
    extends HandlerEnd c fw kept m where
  err : ∃ σ' h' tb' eb,
    ProverX64V3Clmul.KeccakGkr.Frame c.rt c.σ σ'
      (fun p ↦ SegW c.sa c.h c.s.seg c.pg c.n p ∨ TableMem tb' p ∨ c.W p)
      (InRegions c.h.blocks) c.m0 m ∧
    SegHeld σ' m.dmem c.sa h' s' c.pg c.pgt c.ga c.n c.gh tb' ∧ s'.mem.g = c.s.mem.g ∧
    TableStep c.tb tb' ∧ LiveSwap c.σ σ' c.h.blocks (h'.blocks ++ tableNew c.tb tb' ++ eb) ∧
    (∀ b ∈ h'.blocks ++ eb,
      b ∈ c.h.blocks ∨ Handed (c.S + 8) c.σ σ' (InRegions c.h.blocks) c.m0 m b.1 b.2) ∧
    (∀ b ∈ tableNew c.tb tb', Handed (c.S + 8) c.σ σ' (InRegions c.h.blocks) c.m0 m b.1 b.2) ∧
    (∀ e ∈ emptyCtrls h', e ∈ emptyCtrls c.h) ∧
    (∀ b ∈ eb, b ∉ h'.blocks ++ tableNew c.tb tb') ∧ Res eb m

/-- The error stored at `192(%rsp)`, its fault's tag `tag`. -/
def ErrStored (c : HCtx) (tag : Nat) (eb : List Region) (m : MachineData) : Prop :=
  ErrAt m.dmem (c.R + 192#64) eb ∧ WordAt m.dmem (c.R + 216#64) 4 tag

/-- The error stored at `o(%rsp)`, its fault's tag `tag` at `o + 24`. -/
def ErrStoredAt (c : HCtx) (o tag : Nat) (eb : List Region) (m : MachineData) : Prop :=
  ErrAt m.dmem (c.R + BitVec.ofNat 64 o) eb ∧ WordAt m.dmem (c.R + BitVec.ofNat 64 (o + 24)) 4 tag

/-- `ErrStored` is `ErrStoredAt` at `192`. -/
theorem errStored_eq (c : HCtx) (tag : Nat) : ErrStored c tag = ErrStoredAt c 192 tag := rfl

/-! ## The program's sites across a handler -/

variable [Kraken.Labels] {c : HCtx} {P : BitVec 64 → Prop}

/-- **The constructor from `SitesAt`**: the sites at `c.m0` and their bytes (`sitesFoot`) apart
from the runtime, the segment's writes, `TABLE` and the handler's writes. -/
theorem SitesFoot.of_sitesAt (hs : SitesAt c.m0.dmem (BitVec.ofNat 64 c.prog))
    (hap : ∀ q, sitesFoot c.m0.dmem (BitVec.ofNat 64 c.prog) q →
      ¬ c.σ.own q ∧ ¬ SegW c.sa c.h c.s.seg c.pg c.n q ∧ ¬ TableMem c.tb q ∧ ¬ c.W q) :
    SitesFoot c (sitesFoot c.m0.dmem (BitVec.ofNat 64 c.prog)) :=
  ⟨fun _ he ↦ hs.of_foot he, fun _ he _ hq ↦ sitesFoot_of_agree he hq,
    fun _ hq ↦ hs.foot_mapped hq, fun q hq ↦ (hap q hq).1,
    fun q hq ↦ (hap q hq).2.1, fun q hq ↦ (hap q hq).2.2.1, fun q hq ↦ (hap q hq).2.2.2⟩

/-- **A step from the handler's entry keeps a byte** of data memory that is none of the
runtime's, the segment's (`SegW`), `TABLE`'s or the step's own writes `W`. -/
theorem SegStep.keeps_entry {S : Nat} {W : BitVec 64 → Prop} {σ' : RtState} {h' : SegHdrs}
    {s' : SegMem GPow} {tb' : Option GPowHdr} {m : MachineData}
    (hs : SegStep c.rt S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W σ' h' s' tb' c.m0 m)
    {p : BitVec 64} (hm : (c.m0.dmem.get? p).isSome) (ho : ¬ c.σ.own p)
    (hseg : ¬ SegW c.sa c.h c.s.seg c.pg c.n p) (htb : ¬ TableMem c.tb p) (hW : ¬ W p) :
    m.dmem.get? p = c.m0.dmem.get? p := by
  refine hs.frame.2.2.2.1 p fun h ↦ ?_
  rcases h with ho' | (hw | ht | hw) | hb | hn
  · exact ho ho'
  · exact hseg hw
  · rcases ht with ht | ⟨x, hx, hin⟩
    · exact htb (.inl ht)
    · cases htb' : c.tb with
      | some y =>
        rw [hs.table (by rw [htb']; rfl), htb'] at hx
        exact htb (.inr ⟨x, by rw [htb', hx], hin⟩)
      | none =>
        obtain ⟨b, hb, hpb⟩ := hin
        have hnew : b ∈ tableNew c.tb tb' := by rw [htb', hx]; exact hb
        rcases (handed_byte (hs.tableHanded b hnew) hpb).1 with ho' | hn | hb'
        · exact ho ho'
        · exact absurd hm (by simpa using hn)
        · exact hseg (segW_of_blocks hb')
  · exact hW hw
  · exact hseg (segW_of_blocks hb)
  · exact absurd hm (by simpa using hn)

/-- **A byte the runtime does not own at the handler's entry** stays not its own across a step,
if it was data memory and none of the segment's. -/
theorem SegStep.not_own_entry {S : Nat} {W : BitVec 64 → Prop} {σ' : RtState} {h' : SegHdrs}
    {s' : SegMem GPow} {tb' : Option GPowHdr} {m : MachineData}
    (hs : SegStep c.rt S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W σ' h' s' tb' c.m0 m)
    {p : BitVec 64} (hm : (c.m0.dmem.get? p).isSome) (ho : ¬ c.σ.own p)
    (hseg : ¬ SegW c.sa c.h c.s.seg c.pg c.n p) : ¬ σ'.own p := fun ho' ↦ by
  rcases hs.own ho' with h | h | h
  · exact ho h
  · exact absurd hm (by simpa using h)
  · exact hseg (segW_of_blocks h)

/-- **A step from the handler's entry keeps the sites' bytes**, whatever it writes beside them. -/
theorem SitesFoot.step (hP : SitesFoot c P) {S : Nat} {W : BitVec 64 → Prop} {σ' : RtState}
    {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr} {m : MachineData}
    (hW : ∀ p, P p → ¬ W p)
    (hs : SegStep c.rt S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W σ' h' s' tb' c.m0 m)
    {p : BitVec 64} (hp : P p) : m.dmem.get? p = c.m0.dmem.get? p :=
  hs.keeps_entry (hP.mapped p hp) (hP.notOwned p hp) (hP.seg p hp) (hP.table p hp) (hW p hp)

/-- **The sites after a step**: in memory that agrees on their bytes with the step's end. -/
theorem SitesFoot.sitesAt_step (hP : SitesFoot c P) {S : Nat} {W : BitVec 64 → Prop}
    {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr} {m : MachineData}
    (hW : ∀ p, P p → ¬ W p)
    (hs : SegStep c.rt S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W σ' h' s' tb' c.m0 m)
    {d : DataMem} (hd : ∀ p, P p → d.get? p = m.dmem.get? p) :
    SitesAt d (BitVec.ofNat 64 c.prog) :=
  hP.sites d fun p hp ↦ (hd p hp).trans (hP.step hW hs hp)

/-- **The sites in memory that agrees with the entry outside the frame.** -/
theorem PieceCore.sitesAt_off (H : PieceCore c) (d : DataMem)
    (hd : ∀ p, ¬ InRange (frameReg c.R).1 (frameReg c.R).2 p → d.get? p = c.m0.dmem.get? p) :
    SitesAt d (BitVec.ofNat 64 c.prog) :=
  have ⟨_, hP⟩ := H.sites
  hP.sites d fun p hp ↦ hd p fun hin ↦ hP.w p hp (.inr hin)

/-- **The sites' bytes are `ExecError::new`'s to read** at a call (RSP `R - 8`, `S` bytes of
stack) from memory that agrees with the entry outside the frame (`SitesOff`). -/
theorem PieceCore.sitesOff (H : PieceCore c) {m : MachineData} (hrsp : rspOf m = c.R - 8#64)
    (hd : ∀ p, ¬ InRange (frameReg c.R).1 (frameReg c.R).2 p → m.dmem.get? p = c.m0.dmem.get? p) :
    SitesOff c.σ m c.S (BitVec.ofNat 64 c.prog) := by
  obtain ⟨P, hP⟩ := H.sites
  intro q hq
  have hPq := hP.foot m.dmem (fun p hp ↦ hd p fun hin ↦ hP.w p hp (.inr hin)) q hq
  refine ⟨hP.notOwned q hPq, fun hs ↦ hP.w q hPq (.inl ?_)⟩
  unfold scratchRet at hs ⊢
  rw [hrsp] at hs
  rw [H.rsp, show c.R - BitVec.ofNat 64 (c.S + 8) = c.R - 8#64 - BitVec.ofNat 64 c.S by
    rw [BitVec.ofNat_add]; ring]
  exact Nat.lt_of_lt_of_le hs (by omega)

/-- **The strings `ExecError::new` reads** at a call (RSP `R - 8`, `S` bytes of stack) from memory
that agrees with the entry outside the frame (`ErrConstsAt`). -/
theorem PieceCore.errConstsAt (H : PieceCore c) {m : MachineData} (hrsp : rspOf m = c.R - 8#64)
    (hd : ∀ p, ¬ InRange (frameReg c.R).1 (frameReg c.R).2 p → m.dmem.get? p = c.m0.dmem.get? p) :
    ErrConstsAt c.σ m c.S := by
  refine ⟨fun pr hpr i hi ↦ (hd _ ?_).trans (H.errConsts.1 pr hpr i hi), fun r hr ↦ ?_⟩
  · exact fun hf ↦
      ((H.errConsts.2 (addrOf pr.1, pr.2.length) (List.mem_map_of_mem hpr)).2.2 i hi).2.1 (.inr hf)
  · obtain ⟨hnw, hap, hb⟩ := H.errConsts.2 r hr
    exact ⟨hnw, by rw [hrsp]; exact hap, fun i hi ↦ (hb i hi).1⟩

/-- A call's stack and return slot (RSP `R - 8`, `S` bytes) are the handler's (`c.W`). -/
theorem PieceCore.w_of_scratch (H : PieceCore c) {m : MachineData} (hrsp : rspOf m = c.R - 8#64)
    {q : BitVec 64} (hs : scratchRet m c.S q) : c.W q := by
  left
  unfold scratchRet at hs ⊢
  rw [hrsp] at hs
  rw [H.rsp, show c.R - BitVec.ofNat 64 (c.S + 8) = c.R - 8#64 - BitVec.ofNat 64 c.S by
    rw [BitVec.ofNat_add]; ring]
  exact Nat.lt_of_lt_of_le hs (by omega)

section
variable {S : Nat} {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr}
  {m m' : MachineData}

/-- **The sites after a step** from the handler's entry, at a call (RSP `R - 8`) from memory that
agrees with the step's end outside the frame: `SitesAt`, and their bytes `ExecError::new`'s to
read under the step's runtime (`SitesOff`). -/
theorem PieceCore.sitesOff_step (H : PieceCore c)
    (hs : SegStep c.rt S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h' s' tb' c.m0 m)
    (hrsp : rspOf m' = c.R - 8#64)
    (hd : ∀ p, ¬ InRange (frameReg c.R).1 (frameReg c.R).2 p → m'.dmem.get? p = m.dmem.get? p) :
    SitesAt m'.dmem (BitVec.ofNat 64 c.prog) ∧ SitesOff σ' m' c.S (BitVec.ofNat 64 c.prog) := by
  obtain ⟨P, hP⟩ := H.sites
  have hag : ∀ p, P p → m'.dmem.get? p = c.m0.dmem.get? p := fun p hp ↦
    (hd p fun hin ↦ hP.w p hp (.inr hin)).trans (hP.step hP.w hs hp)
  refine ⟨hP.sites _ hag, fun q hq ↦ ?_⟩
  have hPq := hP.foot m'.dmem hag q hq
  exact ⟨hs.not_own_entry (hP.mapped q hPq) (hP.notOwned q hPq) (hP.seg q hPq),
    fun hsc ↦ hP.w q hPq (H.w_of_scratch hrsp hsc)⟩

/-- **The strings `ExecError::new` reads after a step** from the handler's entry, at a call (RSP
`R - 8`) from memory that agrees with the step's end outside the frame (`ErrConstsAt` under the
step's runtime). -/
theorem PieceCore.errConstsAt_step (H : PieceCore c)
    (hs : SegStep c.rt S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h' s' tb' c.m0 m)
    (hrsp : rspOf m' = c.R - 8#64)
    (hd : ∀ p, ¬ InRange (frameReg c.R).1 (frameReg c.R).2 p → m'.dmem.get? p = m.dmem.get? p) :
    ErrConstsAt σ' m' c.S := by
  -- A string's byte: data memory at the entry, kept by the step and the frame's writes.
  have hbyte : ∀ r ∈ errConstRegions, ∀ i < r.2,
      (c.m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome →
      m'.dmem.get? (r.1 + BitVec.ofNat 64 i) = c.m0.dmem.get? (r.1 + BitVec.ofNat 64 i) ∧
        ¬ σ'.own (r.1 + BitVec.ofNat 64 i) := fun r hr i hi hm ↦ by
    obtain ⟨ho, hw, hseg, htb⟩ := (H.errConsts.2 r hr).2.2 i hi
    exact ⟨(hd _ fun hf ↦ hw (.inr hf)).trans (hs.keeps_entry hm ho hseg htb hw),
      hs.not_own_entry hm ho hseg⟩
  have hmap : ∀ pr ∈ ProverX64V3Clmul.Execute.errConsts, ∀ i < pr.2.length,
      (c.m0.dmem.get? (addrOf pr.1 + BitVec.ofNat 64 i)).isSome := fun pr hpr i hi ↦ by
    rw [H.errConsts.1 pr hpr i hi]; rfl
  refine ⟨fun pr hpr i hi ↦ ?_, fun r hr ↦ ?_⟩
  · rw [(hbyte _ (List.mem_map_of_mem hpr) i hi (hmap pr hpr i hi)).1]
    exact H.errConsts.1 pr hpr i hi
  · obtain ⟨hnw, hap, -⟩ := H.errConsts.2 r hr
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hr
    exact ⟨hnw, by rw [hrsp]; exact hap, fun i hi ↦ (hbyte _ hr i hi (hmap pr hpr i hi)).2⟩

end

end

end ProverX64V3Clmul.Execute.SegWalk
