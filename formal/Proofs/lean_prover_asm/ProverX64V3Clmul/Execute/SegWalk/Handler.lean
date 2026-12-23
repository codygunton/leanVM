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

/-- **The hint's 40 bytes**: data memory that does not wrap, not the runtime's or a GOT slot, apart
from the frame, the machine's regions, the static empty groups, `TABLE`, its blocks and the stack. -/
structure HintOk [Kraken.Labels] (c : HCtx) : Prop where
  mapped : Mapped c.m0.dmem c.q hintBytes
  noWrap : NoWrap c.q hintBytes
  notOwned : NotOwned c.σ [(c.q, hintBytes)]
  got : GotApart c.q hintBytes
  frame : Apart c.q hintBytes (frameReg c.R).1 (frameReg c.R).2
  seg : ∀ r ∈ c.regs, Apart c.q hintBytes r.1 r.2
  empty : ∀ e ∈ emptyCtrls c.h, Apart c.q hintBytes e 16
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

/-- **The bytes the program's sites at `p` occupy** in `d` (`SitesAt`'s reads): the four words at
`32`, `40`, `56` and `64`; the functions' and the lines' slices; each function's name pointer and
length words and the name's bytes. -/
def sitesFoot (d : DataMem) (p q : BitVec 64) : Prop :=
  (∃ j < 8, q = p + 32#64 + BitVec.ofNat 64 j) ∨ (∃ j < 8, q = p + 40#64 + BitVec.ofNat 64 j) ∨
  (∃ j < 8, q = p + 56#64 + BitVec.ofNat 64 j) ∨ (∃ j < 8, q = p + 64#64 + BitVec.ofNat 64 j) ∨
  ∃ fp fl lp ll : Nat, WordAt d (p + 32#64) 8 fp ∧ WordAt d (p + 40#64) 8 fl ∧
    WordAt d (p + 56#64) 8 lp ∧ WordAt d (p + 64#64) 8 ll ∧
    ((∃ j < 32 * fl, q = BitVec.ofNat 64 fp + BitVec.ofNat 64 j) ∨
     (∃ j < 4 * ll, q = BitVec.ofNat 64 lp + BitVec.ofNat 64 j) ∨
     ∃ i < fl, (∃ j < 8, q = BitVec.ofNat 64 (fp + 32 * i + 8) + BitVec.ofNat 64 j) ∨
       (∃ j < 8, q = BitVec.ofNat 64 (fp + 32 * i + 16) + BitVec.ofNat 64 j) ∨
       ∃ sp sl : Nat, WordAt d (BitVec.ofNat 64 (fp + 32 * i + 8)) 8 sp ∧
         WordAt d (BitVec.ofNat 64 (fp + 32 * i + 16)) 8 sl ∧
         ∃ j < sl, q = BitVec.ofNat 64 sp + BitVec.ofNat 64 j)

/-- Two words read at the same address are the same. -/
theorem wordAt_val_eq {d : DataMem} {a : BitVec 64} {n v v' : Nat} (h : WordAt d a n v)
    (h' : WordAt d a n v') : v = v' :=
  h.2.symm.trans h'.2

/-- **The program's sites' bytes are data memory.** -/
theorem SitesAt.foot_mapped {d : DataMem} {p : BitVec 64} (hs : SitesAt d p) {q : BitVec 64}
    (hq : sitesFoot d p q) : (d.get? q).isSome := by
  obtain ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, hmf, hml, hn⟩ := hs
  rcases hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ |
    ⟨fp', fl', lp', ll', hfp', hfl', hlp', hll', hq⟩
  · exact hfp.1 j hj
  · exact hfl.1 j hj
  · exact hlp.1 j hj
  · exact hll.1 j hj
  obtain rfl := wordAt_val_eq hfp' hfp
  obtain rfl := wordAt_val_eq hfl' hfl
  obtain rfl := wordAt_val_eq hlp' hlp
  obtain rfl := wordAt_val_eq hll' hll
  rcases hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨sp, sl, hsp, hsl, j, hj, rfl⟩⟩
  · exact hmf j hj
  · exact hml j hj
  · obtain ⟨sp, sl, hsp, -, -, -⟩ := hn i hi
    exact hsp.1 j hj
  · obtain ⟨sp, sl, -, hsl, -, -⟩ := hn i hi
    exact hsl.1 j hj
  · obtain ⟨sp', sl', hsp', hsl', -, hm⟩ := hn i hi
    obtain rfl := wordAt_val_eq hsp hsp'
    obtain rfl := wordAt_val_eq hsl hsl'
    exact hm j hj

/-- **The program's sites hold in every memory that agrees on their bytes.** -/
theorem SitesAt.of_foot {d d' : DataMem} {p : BitVec 64} (hs : SitesAt d p)
    (he : ∀ q, sitesFoot d p q → d'.get? q = d.get? q) : SitesAt d' p := by
  obtain ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, hmf, hml, hn⟩ := hs
  have foot : ∀ {q}, ((∃ j < 32 * fl, q = BitVec.ofNat 64 fp + BitVec.ofNat 64 j) ∨
      (∃ j < 4 * ll, q = BitVec.ofNat 64 lp + BitVec.ofNat 64 j) ∨
      ∃ i < fl, (∃ j < 8, q = BitVec.ofNat 64 (fp + 32 * i + 8) + BitVec.ofNat 64 j) ∨
        (∃ j < 8, q = BitVec.ofNat 64 (fp + 32 * i + 16) + BitVec.ofNat 64 j) ∨
        ∃ sp sl : Nat, WordAt d (BitVec.ofNat 64 (fp + 32 * i + 8)) 8 sp ∧
          WordAt d (BitVec.ofNat 64 (fp + 32 * i + 16)) 8 sl ∧
          ∃ j < sl, q = BitVec.ofNat 64 sp + BitVec.ofNat 64 j) → d'.get? q = d.get? q :=
    fun h ↦ he _ (.inr (.inr (.inr (.inr ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, h⟩))))
  have mapped : ∀ {a : BitVec 64} {n : Nat}, Mapped d a n →
      (∀ j < n, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      Mapped d' a n :=
    fun hm he j hj ↦ by rw [he j hj]; exact hm j hj
  refine ⟨fp, fl, lp, ll, hfp.of_agree fun j hj ↦ he _ (.inl ⟨j, hj, rfl⟩),
    hfl.of_agree fun j hj ↦ he _ (.inr (.inl ⟨j, hj, rfl⟩)),
    hlp.of_agree fun j hj ↦ he _ (.inr (.inr (.inl ⟨j, hj, rfl⟩))),
    hll.of_agree fun j hj ↦ he _ (.inr (.inr (.inr (.inl ⟨j, hj, rfl⟩)))),
    mapped hmf fun j hj ↦ foot (.inl ⟨j, hj, rfl⟩),
    mapped hml fun j hj ↦ foot (.inr (.inl ⟨j, hj, rfl⟩)), fun i hi ↦ ?_⟩
  obtain ⟨sp, sl, hsp, hsl, hlt, hm⟩ := hn i hi
  exact ⟨sp, sl, hsp.of_agree fun j hj ↦ foot (.inr (.inr ⟨i, hi, .inl ⟨j, hj, rfl⟩⟩)),
    hsl.of_agree fun j hj ↦ foot (.inr (.inr ⟨i, hi, .inr (.inl ⟨j, hj, rfl⟩)⟩)), hlt,
    mapped hm fun j hj ↦ foot (.inr (.inr ⟨i, hi, .inr (.inr ⟨sp, sl, hsp, hsl, j, hj, rfl⟩)⟩))⟩

/-- **The program's sites by their bytes `P`** at `c.m0`: `SitesAt` in every memory that agrees
with `c.m0` on `P`; `P` data memory, not the runtime's, and apart from what a call on the segment
(`SegW`, the segment's blocks among it), `TABLE` and the handler (`c.W`) write, so that a step
keeps it (`SitesFoot.step`). The sites lie in read-only data; `SitesFoot.of_sitesAt` takes
`P := sitesFoot`. -/
structure SitesFoot [Kraken.Labels] (c : HCtx) (P : BitVec 64 → Prop) : Prop where
  sites : ∀ d : DataMem, (∀ p, P p → d.get? p = c.m0.dmem.get? p) →
    SitesAt d (BitVec.ofNat 64 c.prog)
  mapped : ∀ p, P p → (c.m0.dmem.get? p).isSome
  notOwned : ∀ p, P p → ¬ c.σ.own p
  seg : ∀ p, P p → ¬ SegW c.sa c.h c.s.seg c.pg c.n p
  table : ∀ p, P p → ¬ TableMem c.tb p
  w : ∀ p, P p → ¬ c.W p

/-- **What every handler's precondition holds** at its entry `c.m0`, hint or opcode: `HFrame`,
R10 the segment, the loop's locals, the program's sites by their bytes (`SitesFoot`). -/
structure HCore [Kraken.Labels] (c : HCtx) : Prop extends HFrame c where
  r10 : reg c.m0 .r10 = c.sa
  locals : HintLocals c.m0.dmem c.R c.sa c.fp c.prog c.pc
  sites : ∃ P, SitesFoot c P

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
handed out; the error `Res eb m` (as `ErrAt` at `192(%rsp)` with its fault's tag, or partly in
registers at an exit that has not stored it). -/
structure ErrOut [Kraken.Labels] (c : HCtx) (fw : BitVec 64 → Prop) (kept : List Reg64)
    (s' : SegMem GPow) (Res : List Region → MachineData → Prop) (m : MachineData) : Prop
    extends HandlerEnd c fw kept m where
  err : ∃ σ' h' tb' eb,
    ProverX64V3Clmul.KeccakGkr.Frame c.rt c.σ σ'
      (fun p ↦ SegW c.sa c.h c.s.seg c.pg c.n p ∨ TableMem tb' p ∨ c.W p)
      (InRegions c.h.blocks) c.m0 m ∧
    SegHeld σ' m.dmem c.sa h' s' c.pg c.pgt c.ga c.n c.gh tb' ∧ s'.mem.g = c.s.mem.g ∧
    TableStep c.tb tb' ∧ LiveSwap c.σ σ' c.h.blocks (h'.blocks ++ tableNew c.tb tb' ++ eb) ∧
    (∀ b ∈ h'.blocks ++ tableNew c.tb tb' ++ eb,
      b ∈ c.h.blocks ∨ Handed (c.S + 8) c.σ σ' (InRegions c.h.blocks) c.m0 m b.1 b.2) ∧
    Res eb m

/-- The error stored at `192(%rsp)`, its fault's tag `tag`. -/
def ErrStored (c : HCtx) (tag : Nat) (eb : List Region) (m : MachineData) : Prop :=
  ErrAt m.dmem (c.R + 192#64) eb ∧ WordAt m.dmem (c.R + 216#64) 4 tag

/-! ## The program's sites across a handler -/

variable [Kraken.Labels] {c : HCtx} {P : BitVec 64 → Prop}

/-- **The constructor from `SitesAt`**: the sites at `c.m0` and their bytes (`sitesFoot`) apart
from the runtime, the segment's writes, `TABLE` and the handler's writes. -/
theorem SitesFoot.of_sitesAt (hs : SitesAt c.m0.dmem (BitVec.ofNat 64 c.prog))
    (hap : ∀ q, sitesFoot c.m0.dmem (BitVec.ofNat 64 c.prog) q →
      ¬ c.σ.own q ∧ ¬ SegW c.sa c.h c.s.seg c.pg c.n q ∧ ¬ TableMem c.tb q ∧ ¬ c.W q) :
    SitesFoot c (sitesFoot c.m0.dmem (BitVec.ofNat 64 c.prog)) :=
  ⟨fun _ he ↦ hs.of_foot he, fun _ hq ↦ hs.foot_mapped hq, fun q hq ↦ (hap q hq).1,
    fun q hq ↦ (hap q hq).2.1, fun q hq ↦ (hap q hq).2.2.1, fun q hq ↦ (hap q hq).2.2.2⟩

/-- **A step from the handler's entry keeps the sites' bytes**, whatever it writes beside them. -/
theorem SitesFoot.step (hP : SitesFoot c P) {S : Nat} {W : BitVec 64 → Prop} {σ' : RtState}
    {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr} {m : MachineData}
    (hW : ∀ p, P p → ¬ W p)
    (hs : SegStep c.rt S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W σ' h' s' tb' c.m0 m)
    {p : BitVec 64} (hp : P p) : m.dmem.get? p = c.m0.dmem.get? p := by
  have hseg := hP.seg p hp
  refine hs.frame.2.2.2.1 p fun h ↦ ?_
  rcases h with ho | (hw | ht | hw) | hb | hn
  · exact hP.notOwned p hp ho
  · exact hseg hw
  · rcases ht with ht | ⟨x, hx, hin⟩
    · exact hP.table p hp (.inl ht)
    · cases htb : c.tb with
      | some y =>
        rw [hs.table (by rw [htb]; rfl), htb] at hx
        exact hP.table p hp (.inr ⟨x, by rw [htb, hx], hin⟩)
      | none =>
        obtain ⟨b, hb, hpb⟩ := hin
        have hnew : b ∈ tableNew c.tb tb' := by rw [htb, hx]; exact hb
        rcases (handed_byte (hs.tableHanded b hnew) hpb).1 with ho | hn | hb'
        · exact hP.notOwned p hp ho
        · exact absurd (hP.mapped p hp) (by simpa using hn)
        · exact hseg (segW_of_blocks hb')
  · exact hW p hp hw
  · exact hseg (segW_of_blocks hb)
  · exact absurd (hP.mapped p hp) (by simpa using hn)

/-- **The sites after a step**: in memory that agrees on their bytes with the step's end. -/
theorem SitesFoot.sitesAt_step (hP : SitesFoot c P) {S : Nat} {W : BitVec 64 → Prop}
    {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr} {m : MachineData}
    (hW : ∀ p, P p → ¬ W p)
    (hs : SegStep c.rt S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W σ' h' s' tb' c.m0 m)
    {d : DataMem} (hd : ∀ p, P p → d.get? p = m.dmem.get? p) :
    SitesAt d (BitVec.ofNat 64 c.prog) :=
  hP.sites d fun p hp ↦ (hd p hp).trans (hP.step hW hs hp)

/-- **The sites in memory that agrees with the entry outside the frame.** -/
theorem HCore.sitesAt_off (H : HCore c) (d : DataMem)
    (hd : ∀ p, ¬ InRange (frameReg c.R).1 (frameReg c.R).2 p → d.get? p = c.m0.dmem.get? p) :
    SitesAt d (BitVec.ofNat 64 c.prog) :=
  have ⟨_, hP⟩ := H.sites
  hP.sites d fun p hp ↦ hd p fun hin ↦ hP.w p hp (.inr hin)

end

end ProverX64V3Clmul.Execute.SegWalk
