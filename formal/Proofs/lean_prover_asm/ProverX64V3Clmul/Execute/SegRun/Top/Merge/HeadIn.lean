module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Top.SiteKeep
public import ProverX64V3Clmul.Execute.LoopEnv
public import ProverAsm.Model.Segments.Indep
public import ProverX64V3Clmul.Execute.SegRun.Launch.Keep
public import ProverX64V3Clmul.Execute.SegRun.Outs.Contract
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopB
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TabBlk

/-!
# `segments::run`'s merge (x86-64): from the segments' runs to the merge of output `0`

Part (d), `Ran` (2131) to `MergeHead 0` (2241):

- the model (`ran_segs`): the segments' walks, each from the dispatch's memory (`SegRan`), are the
  model's runs in order (`runSegs_some`, `runSegs_walk`), and the objects hold the state after them
  (`RanKeep.objs` at its cells); or one failed, and so did the dispatch (`ran_failed`);
- the machine: directives 2131 to 2240 collect the outputs (`Option::collect`, a scan for a
  `None`) and copy the prediction's words the merge reads. `HeadInWalk` is that walk's contract
  when every output is `Some`, over the frame's words and the outputs' first words only
  (`Merge.InWalk` proves it);
- `HeadInDrop` is its contract when some output is `None`: the others dropped, to `Fail` (4355)
  (`Merge.InDrop` proves it, given `OutDropSpec`, and closes part (d): `ran_merge`);
- `headIn`, `ran_next`: `MergeAt` at 2241 with no output merged, so `MergeHead 0`
  (`MergeAt.head`); or `Fail`.

`MergeAt i k`: what holds between two merges, at directive `i` with `k` outputs merged: `MergeHead`'s
facts but its words of the output next, and what `MergeHead` does not carry: **no output's block is the
outputs' block** (`OutsHeld.fresh`), which gives `StreamsOff` for every output. It is kept by a leaf that writes only
frame words it does not name (`MergeAt.leaf`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement (allocFailureEntries)

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem Cell)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs mergeAll segmentCount reach execDriver
  segMachine segOut Walk segCells_owns ready_of_prep runSegs_get runSegs_some runSegs_none runSegs_walk bounds
  bounds_length bounds_getD)

open ProverX64V3Clmul.Hints (GPowHdr GPowAt gpowBytes inRange_off inRange_off0)

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes OutAt OutHdrs SlotAt mergedSeg mergeMems PredAt
  ArgsAt OutRowsRan SegRan SegRanFix cellAddr pageCells CellAt outsBlocks)

open ProverAsm.Runtime (SegFixupsAt SegFixupsReads)

open ProverAsm.Commit.X64 (InRange.exists)

@[expose] public section

/-! ## Frame words a leaf writes -/

/-- The frame's words `W` (offset from `R`, bytes). -/
def InWords [Kraken.Labels] (c : Ctx) (W : List (Nat × Nat)) (q : BitVec 64) : Prop :=
  ∃ w ∈ W, InRange (c.R + BitVec.ofNat 64 w.1) w.2 q

/-- The frame's bytes `o` to `o + k` are off the words `W`. -/
abbrev OffW (W : List (Nat × Nat)) (o k : Nat) : Prop := ∀ w ∈ W, o + k ≤ w.1 ∨ w.1 + w.2 ≤ o

/-- The words `W` lie below the frame's saved registers. -/
abbrev Below (W : List (Nat × Nat)) : Prop := ∀ w ∈ W, 0 < w.2 ∧ w.1 + w.2 ≤ 2392

/-- The offsets of `HeadSlots`' words. -/
def slotOffs : List Nat :=
  [8, 120, 272, 320, 440, 1016, 760, 752, 1008, 976, 656, 968, 1000, 992, 64, 744, 984, 432]

/-- The offsets and sizes of the frame's words `MergeAt` names, `HeadSlots`' aside: the outputs'
(`16`, `24`, `104`, `192`), the bounds' (`72`, `80`, `112`, `424`), the setup's, the prediction and
its arguments, its cursors' pointers, the g-power table. -/
def mergeWords : List (Nat × Nat) :=
  [(16, 8), (24, 8), (104, 8), (192, 8), (72, 8), (80, 8), (112, 8), (424, 8), (224, 8), (312, 8),
    (952, 8), (248, 8), (896, 4), (696, 4), (700, 4), (692, 4), (328, 96), (480, 8), (256, 8),
    (1744, 648)]

/-! ## Between two merges -/

/-- **The outputs, `k` of them merged**, in memory `d`: `MergeHead.model`'s facts, its witnesses
named, but the words of the output next; the outputs' blocks are pairwise apart and none is the
outputs' block. -/
structure Merged [ObPin] [Host] (c : Ctx) (yp : WalkState GPow) (p : Prediction Arg) (n k : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (d : DataMem) (s' : WalkState GPow) (gs : List SegOut)
    (w : WalkState GPow) (ob : BitVec 64) (obl : Nat → List Region) : Prop where
  run : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs))
  len : gs.length = segmentCount n c.threads
  le : k ≤ gs.length
  merged : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1)
    0 s' (gs.take k) = some w
  fits : Fits w.1 w.2.1 (gs.drop k)
  objs : ObjsHeld c σ tb d w (c.es0 ++ es') bl
  outs : ∀ i (g : SegOut), gs[i]? = some g →
    let g' : SegOut := if i < k then (g.1, mergedSeg ((mergeMems c.plan p (Pass.bs n c.threads)
      ((Pass.bs n c.threads).length - 1) 0 s' gs).getD i s'.1) g
      (Nat.beq (i + 1) gs.length), g.2.2) else g
    (∃ x : OutHdrs, OutAt d (slot ob i) x g' ∧ x.seg.seedCtrl.toNat % 16 = 0 ∧
      x.seg.overCtrl.toNat % 16 = 0 ∧ (k ≤ i → x.seg.linkCtrl.toNat % 16 = 0)) ∧
    c.KS.Heap d (slot ob i) (slot ob i + 288#64) (slot ob i + 560#64) g'.1 g'.2.1 g'.2.2
      (obl i) ∧
    ∃ fx fp ctrl tt cp nch addr, SegFixupsAt d (slot ob i) g'.2.1 fp ctrl tt cp nch addr fx ∧
      ∀ q, SegFixupsReads (slot ob i) fp ctrl g'.2.1.fixups.size tt.mask cp nch q →
        InRange (slot ob i) outBytes q ∨ InRegions (obl i) q
  held : OutsPin c yp p n own ob obl gs.length d
  own : (ob, outBytes * gs.length) ∈ own
  base : WordAt d (c.R + 24#64) 8 ob.toNat
  stop : WordAt d (c.R + 104#64) 8 (ob + BitVec.ofNat 64 (outBytes * gs.length)).toNat
  num : WordAt d (c.R + 16#64) 8 gs.length

/-- **Between two merges**, at directive `i` with `k` outputs merged (the module doc). -/
structure MergeAt [ObPin] [Host] (c : Ctx) (i : Nat) (s t yp : WalkState GPow) (p : Prediction Arg)
    (n k : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c i σ (bl ++ own) tb st
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  passE : PassE c p n yp es'
  site : SiteIn c σ tb (bl ++ own) st.data.dmem
  slots : ∃ it, HeadSlots c it st.data.dmem
  env : RunEnv c σ tb st.data.dmem ∧ ArgsEnv c σ st.data.dmem
  fit : StartsFit p (Pass.bs n c.threads) ∧ ArgsFit p (Pass.bs n c.threads)
  pred : ∃ hc hd ha, PredAt st.data.dmem (c.R + 328#64) hc hd p ∧
    ArgsAt st.data.dmem (c.R + 384#64) ha p.args ∧
    hc.block 8 ⊆ own ∧ hd.block 8 ⊆ own ∧ ha.block 48 ⊆ own ∧
    WordAt st.data.dmem (c.R + 480#64) 8 hc.ptr.toNat ∧ WordAt st.data.dmem (c.R + 256#64) 8 hd.ptr.toNat ∧
    ∀ (ob : BitVec 64) (L : Nat), WordAt st.data.dmem (c.R + 24#64) 8 ob.toNat →
      WordAt st.data.dmem (c.R + 16#64) 8 L → ∀ x ∈ hc.block 8 ++ hd.block 8, x ≠ (ob, outBytes * L)
  setup : let nn := min p.at2.cursors.length p.dcur.length
    nn < 2 ^ 60 ∧ WordAt st.data.dmem (c.R + 224#64) 8 nn ∧
    WordAt st.data.dmem (c.R + 312#64) 8 (8 * nn) ∧
    WordAt st.data.dmem (c.R + 952#64) 8 (nn &&& 1152921504606846968) ∧
    WordAt st.data.dmem (c.R + 248#64) 8 ((8 * nn) &&& 9223372036854775744) ∧
    WordAt st.data.dmem (c.R + 896#64) 4 p.at2.fp ∧ WordAt st.data.dmem (c.R + 696#64) 4 p.at2.nextFree ∧
    WordAt st.data.dmem (c.R + 700#64) 4 p.stride ∧ WordAt st.data.dmem (c.R + 692#64) 4 p.dnf
  bounds : ∃ bp : BitVec 64,
    WordAt st.data.dmem (c.R + 112#64) 8 bp.toNat ∧
    WordAt st.data.dmem (c.R + 80#64) 8 (segmentCount n c.threads + 1) ∧
    (∀ i < segmentCount n c.threads + 1, WordAt st.data.dmem (bp + BitVec.ofNat 64 (8 * i)) 8
      ((Pass.bs n c.threads).getD i 0)) ∧
    (bp, 8 * (segmentCount n c.threads + 1)) ∈ own ∧
    WordAt st.data.dmem (c.R + 424#64) 8 (segmentCount n c.threads) ∧
    WordAt st.data.dmem (c.R + 72#64) 8 (segmentCount n c.threads)
  model : ∃ s' gs w ob obl, Merged c yp p n k es' bl own σ tb st.data.dmem s' gs w ob obl
  ownLive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2
  disj : Disjoint (bl ++ own)
  objs : Disjoint ([(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes), (c.ra, runBytes),
      (c.la, 24)] ++ bl ++ own) ∧ Mapped st.data.dmem (c.R - 8#64) 2456 ∧
    Mapped st.data.dmem c.ma memBytes ∧ Mapped st.data.dmem c.ra runBytes

/-! ## The walk from `Ran` to the first merge -/

/-- The words directives 2131 to 2240 write. -/
def inW : List (Nat × Nat) :=
  [(16, 8), (24, 8), (104, 8), (176, 8), (192, 8), (224, 8), (240, 8), (248, 8), (256, 8), (312, 8),
    (424, 8), (480, 8), (692, 4), (696, 4), (700, 4), (896, 4), (952, 8), (1680, 24), (1704, 8),
    (1736, 8)]

/-- **What directives 2131 to 2240 read**: `L` outputs at `ob`, off the frame; RBX their bytes; the
frame's words: the outputs' `Vec` (`528`, `536`), `L` (`72`), the bounds' count (`80`), the
prediction's cursors' (`336`, `344`) and steps' (`368`, `376`) pointers and lengths, its frame,
`next_free` and their steps. -/
structure InPre [Host] (c : Ctx) (L nc nd : Nat) (ob cp dp : BitVec 64) (fp nf sr dn : Nat)
    (st : MachineState) : Prop where
  at' : c.At 2131 st
  df : st.data.df = false
  rbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * L)
  pos : 0 < L
  frame : Mapped st.data.dmem (c.R - 8#64) 2456 ∧ NoWrap (c.R - 8#64) 2456
  num : WordAt st.data.dmem (c.R + 72#64) 8 L
  vec : WordAt st.data.dmem (c.R + 528#64) 8 L ∧ WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat
  bnds : WordAt st.data.dmem (c.R + 80#64) 8 (L + 1)
  curs : WordAt st.data.dmem (c.R + 336#64) 8 cp.toNat ∧ WordAt st.data.dmem (c.R + 344#64) 8 nc
  dcurs : WordAt st.data.dmem (c.R + 368#64) 8 dp.toNat ∧ WordAt st.data.dmem (c.R + 376#64) 8 nd
  small : min nc nd < 2 ^ 60
  regs : WordAt st.data.dmem (c.R + 352#64) 4 fp ∧ WordAt st.data.dmem (c.R + 356#64) 4 nf ∧
    WordAt st.data.dmem (c.R + 416#64) 4 sr ∧ WordAt st.data.dmem (c.R + 420#64) 4 dn
  obLow : ob.toNat + outBytes * L < 2 ^ 64
  obOff : Apart (c.R - 8#64) 2456 ob (outBytes * L)

/-- **What they leave** (from memory `d`): at 2241, memory changed only at `inW`'s words, which hold
the outputs' `Vec` (`24`, `104`, `16`, `192`), the merge's setup, and output `0` next. -/
structure InPost [Host] (c : Ctx) (L nc nd : Nat) (ob cp dp : BitVec 64) (fp nf sr dn : Nat)
    (d : DataMem) (st' : MachineState) : Prop where
  at' : c.At 2241 st'
  df : st'.data.df = false
  kept : Kept d st'.data.dmem
  same : SameOutside d st'.data.dmem (InWords c inW)
  outs : WordAt st'.data.dmem (c.R + 24#64) 8 ob.toNat ∧
    WordAt st'.data.dmem (c.R + 104#64) 8 (ob + BitVec.ofNat 64 (outBytes * L)).toNat ∧
    WordAt st'.data.dmem (c.R + 16#64) 8 L ∧ WordAt st'.data.dmem (c.R + 192#64) 8 L
  setup : WordAt st'.data.dmem (c.R + 224#64) 8 (min nc nd) ∧
    WordAt st'.data.dmem (c.R + 312#64) 8 (8 * min nc nd) ∧
    WordAt st'.data.dmem (c.R + 952#64) 8 (min nc nd &&& 1152921504606846968) ∧
    WordAt st'.data.dmem (c.R + 248#64) 8 ((8 * min nc nd) &&& 9223372036854775744) ∧
    WordAt st'.data.dmem (c.R + 896#64) 4 fp ∧ WordAt st'.data.dmem (c.R + 696#64) 4 nf ∧
    WordAt st'.data.dmem (c.R + 700#64) 4 sr ∧ WordAt st'.data.dmem (c.R + 692#64) 4 dn
  ptrs : WordAt st'.data.dmem (c.R + 480#64) 8 cp.toNat ∧ WordAt st'.data.dmem (c.R + 256#64) 8 dp.toNat
  last : WordAt st'.data.dmem (c.R + 424#64) 8 L
  next : WordAt st'.data.dmem (c.R + 240#64) 8 0 ∧ WordAt st'.data.dmem (c.R + 176#64) 8 ob.toNat

/-- **The walk from 2131 to 2241, every output `Some`** (its first word a capacity, not `-1`).
Proved: `headInWalk` (`Merge.InWalk`). -/
def HeadInWalk [Host] (c : Ctx) : Prop :=
  ∀ (L nc nd : Nat) (ob cp dp : BitVec 64) (fp nf sr dn : Nat) (st : MachineState),
    InPre c L nc nd ob cp dp fp nf sr dn st →
      (∀ j < L, ∃ v, WordAt st.data.dmem (slot ob j) 8 v ∧ v < 2 ^ 63) →
      Eventually (step1 Host.exe) (InPost c L nc nd ob cp dp fp nf sr dn st.data.dmem) st

/-- **What the outputs' drops leave** at directive `i` (`drop_glue::<Out>`): their blocks are no longer
the function's; the callees' environment and the objects, which hold `w` and the steps `es`, as they
were; the function's other blocks by name, the outputs' `Vec` (`192`, `24`) among them, which the
tail frees. -/
structure DropPost [Host] (c : Ctx) (yp : WalkState GPow) (n i : Nat) (w : WalkState GPow)
    (es : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c i σ (bl ++ own) tb st
  slots : ∃ it, HeadSlots c it st.data.dmem
  env : RunEnv c σ tb st.data.dmem
  objs : ObjsHeld c σ tb st.data.dmem w es bl
  ownLive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2
  disj : Disjoint (bl ++ own)
  held : ∃ h buf, OwnHeld c yp own (fun _ ↦ False) h buf st.data.dmem ∧
    WordAt st.data.dmem (c.R + 24#64) 8 h.ob.toNat ∧
    WordAt st.data.dmem (c.R + 192#64) 8 h.cap ∧ h.cap = segmentCount n c.threads

/-- **What the walk leaves when an output is `None`** (4355, `.LBB485_696`): the other outputs
dropped (`DropPost`), the objects holding some state. -/
def FailPost [Host] (c : Ctx) (yp : WalkState GPow) (n : Nat) (bl own : List Region)
    (σ : RtState) (tb : Option GPowHdr) (st : MachineState) : Prop :=
  ∃ w es'', DropPost c yp n 4355 w (c.es0 ++ es'') bl own σ tb st

/-- **The walk from 2131 to 4355, some output `None`**: the scan stops at the first `None`, the
outputs after it and then those before it are dropped, each by `drop_glue::<Out>` (`OutDropSpec`),
which gives its blocks back to the runtime. The objects hold some state (`hw`), which no drop
touches; the pool stays in place. Two loops with that call each (2170, 2189). Proved: `headInDrop` (`Merge.InDrop`), given
`OutDropSpec`. -/
def HeadInDrop [Host] (c : Ctx) : Prop :=
  ∀ {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} {ob : BitVec 64} {pg : Nat → BitVec 64}
    {obl : Nat → List Region} {w : WalkState GPow},
    Ran c s t yp p n es' bl own σ tb st → SiteIn c σ tb (bl ++ own) st.data.dmem →
    reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads) →
    RanSegs c yp p n ob pg obl own st.data.dmem →
    RanKeep c yp p n ob pg obl (c.es0 ++ es') bl own σ tb st.data.dmem →
    ObjsHeld c σ tb st.data.dmem w (c.es0 ++ es') bl →
    (∃ j < segmentCount n c.threads, WordAt st.data.dmem (slot ob j) 8 (2 ^ 64 - 1)) →
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨
      ∃ own' σ', own' ⊆ own ∧ SiteIn c σ' tb (bl ++ own') st'.data.dmem ∧
        WalkMem.LinksKept c.ma st.data.dmem st'.data.dmem ∧ FailPost c yp n bl own' σ' tb st') st

end

public section

variable [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d d' : DataMem}

omit [Host] in
/-- The comparison of two words. -/
theorem eq64_apply (a b : BitVec 64) :
    CmpOp.apply .eq .W64 a b = decide (a = b) := by
  simp only [CmpOp.apply, NativeRustcX64.Sym.low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]

/-! ## A leaf on frame words -/

/-- The frame's addresses, and that it ends below `2 ^ 64`. -/
theorem Sofar.frame_addr (h : Sofar c σ lv tb d) :
    c.R.toNat + 2448 ≤ 2 ^ 64 ∧ ∀ t < 2448, (c.R + BitVec.ofNat 64 t).toNat = c.R.toNat + t := by
  obtain ⟨-, -, hR, hS, h4⟩ := h.toNats
  have hn := segRunFrame_eq
  unfold NoWrap at h4
  have hb : c.R.toNat + 2448 ≤ 2 ^ 64 := by omega
  refine ⟨hb, fun t ht ↦ ?_⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := t) (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- **A frame byte off the words `W`** is none of theirs. -/
theorem frameW_off (h : Sofar c σ lv tb d) {W : List (Nat × Nat)} (hW : Below W) {o k : Nat}
    (hon : o + k ≤ 2448) (hav : OffW W o k) {i : Nat} (hi : i < k) :
    ¬ InWords c W (c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨hb, ha⟩ := Sofar.frame_addr h
  rintro ⟨w, hw, hin⟩
  obtain ⟨hw0, hw1⟩ := hW w hw
  have hw2 := hav w hw
  have e1 := ha w.1 (by omega)
  have e2 := ha (o + i) (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1,
    BitVec.add_assoc, ← BitVec.ofNat_add, e2] at hin
  clear e1 e2 ha
  omega

/-- **Frame bytes off the words a leaf writes agree.** -/
theorem frameW_agree (h : Sofar c σ lv tb d) {W : List (Nat × Nat)} (hW : Below W)
    (hs : SameOutside d d' (InWords c W)) {o k : Nat} (hon : o + k ≤ 2448) (hav : OffW W o k) :
    AgreeAt d d' (c.R + BitVec.ofNat 64 o) k :=
  fun _ hi ↦ hs _ (frameW_off h hW hon hav hi)

/-- The words below the saved registers are the call's scratch stack. -/
theorem inWords_scratch (h : Sofar c σ lv tb d) {W : List (Nat × Nat)} (hW : Below W)
    {q : BitVec 64} (hq : InWords c W q) : scratch c.m0 (c.S + segRunFrame) q := by
  obtain ⟨w, hw, hin⟩ := hq
  obtain ⟨hw0, hw1⟩ := hW w hw
  obtain ⟨-, ha⟩ := Sofar.frame_addr h
  have e1 := ha w.1 (by omega)
  obtain ⟨hsb, -, hR, hS, -⟩ := h.toNats
  have hn := segRunFrame_eq
  show InRange c.sb (c.S + segRunFrame) q
  clear ha
  refine ProverAsm.Commit.X64.inRange_sub hin ?_ ?_ <;> rw [hsb, e1] <;> omega

/-- **A leaf on frame words** is a step, and `Sofar` stays. -/
theorem leafW (h : Sofar c σ lv tb d) {W : List (Nat × Nat)} (hW : Below W) (hk : Kept d d')
    (hs : SameOutside d d' (InWords c W)) : Step c σ d σ d' ∧ Sofar c σ lv tb d' :=
  ⟨Step.leaf hk hs fun _ hx ↦ scratchRet_of_scratch (inWords_scratch h hW hx),
    h.write (fun _ hx ↦ .inl (inWords_scratch h hW hx)) hs hk⟩

/-- **`Base` across a leaf on frame words.** -/
theorem Base.leafW {i j : Nat} {st st' : MachineState} (hb : Base c i σ lv tb st)
    {W : List (Nat × Nat)} (hW : Below W) (hat : c.At j st') (hdf : st'.data.df = false)
    (hk : Kept st.data.dmem st'.data.dmem)
    (hs : SameOutside st.data.dmem st'.data.dmem (InWords c W)) : Base c j σ lv tb st' := by
  refine ⟨hat, hdf, ?_, (Merge.leafW hb.sofar hW hk hs).2⟩
  obtain ⟨hsv, hret⟩ := hb.saved
  have hlen : savedRegs.length = 6 := rfl
  refine ⟨fun i hi ↦ WordAt.of_agree (hsv i hi) (frameW_agree hb.sofar hW hs (by omega)
    fun w hw ↦ .inr ?_), WordAt.of_agree hret (frameW_agree hb.sofar hW hs (o := 2440) (k := 8)
    (by decide) fun w hw ↦ .inr ?_)⟩
  · have := (hW w hw).2
    omega
  · have := (hW w hw).2
    omega

/-- **The loop head's frame words** where each stays. -/
theorem slots_of_words {it : BitVec 64}
    (fw : ∀ {o v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) 8 v → o ∈ slotOffs → o + 8 ≤ 2448 →
      WordAt d' (c.R + BitVec.ofNat 64 o) 8 v) (hS : HeadSlots c it d) : HeadSlots c it d' :=
  ⟨fw hS.ma (by decide) (by decide), fw hS.ra (by decide) (by decide),
    fw hS.la (by decide) (by decide), fw hS.res (by decide) (by decide),
    fw hS.pl (by decide) (by decide), fw hS.plan8 (by decide) (by decide),
    fw hS.plan16 (by decide) (by decide), fw hS.plan40 (by decide) (by decide),
    fw hS.plan32 (by decide) (by decide), fw hS.links (by decide) (by decide),
    fw hS.g (by decide) (by decide), fw hS.prog (by decide) (by decide),
    fw hS.counts (by decide) (by decide), fw hS.rows (by decide) (by decide),
    fw hS.inTask (by decide) (by decide), fw hS.zero (by decide) (by decide),
    fw hS.mask (by decide) (by decide), fw hS.anon (by decide) (by decide)⟩

/-- **The loop head's frame words across a leaf on frame words.** -/
theorem slots_leafW (h : Sofar c σ lv tb d) {W : List (Nat × Nat)} (hW : Below W)
    (hs : SameOutside d d' (InWords c W)) (hsl : ∀ o ∈ slotOffs, OffW W o 8) {it : BitVec 64}
    (hS : HeadSlots c it d) : HeadSlots c it d' :=
  slots_of_words (fun hw ho hon ↦ WordAt.of_agree hw (frameW_agree h hW hs hon (hsl _ ho))) hS

/-! ## An output's facts -/

/-- **An output's tables' control bytes are 16-aligned** (`GenTableAt`), at the headers its heap
names. -/
theorem outAt_aligned {o : BitVec 64} {x0 : OutHdrs} {g : SegOut} {b : List Region}
    (hO : OutAt d o x0 g)
    (hH : c.KS.Heap d o (o + 288#64) (o + 560#64) g.1 g.2.1 g.2.2 b) :
    ∃ x : OutHdrs, OutAt d o x g ∧ x.seg.seedCtrl.toNat % 16 = 0 ∧
      x.seg.overCtrl.toNat % 16 = 0 ∧ x.seg.linkCtrl.toNat % 16 = 0 := by
  obtain ⟨hs, es, hc, pcs, x, h, rs, lb, hrun, hseg, hP, -, -⟩ :
    SegWalk.Kit.HeapAt walkConsts d o (o + 288#64) (o + 560#64) g.1 g.2.1 g.2.2 b := hH
  obtain ⟨g1, h1, -⟩ := hP.seedsGen
  obtain ⟨g2, h2, -⟩ := hP.overGen
  obtain ⟨g3, h3, -⟩ := hP.linksGen
  exact ⟨⟨hs, es, hc, pcs, x, x0.lanes⟩, ⟨hrun, hseg, hO.lanes⟩, h1.align, h2.align, h3.align⟩

/-- **The outputs' facts where memory agrees** on the outputs' block, each output's blocks and the
kit's data. -/
theorem Merged.outs_agree [ObPin] {yp : WalkState GPow} {p : Prediction Arg} {n k : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {s' : WalkState GPow}
    {gs : List SegOut} {w : WalkState GPow} {ob : BitVec 64} {obl : Nat → List Region}
    (hM : Merged c yp p n k es' bl own σ tb d s' gs w ob obl)
    (hag : ∀ i < gs.length, ∀ q, InRange ob (outBytes * gs.length) q ∨ InRegions (obl i) q ∨
      InRegions c.KS.ro q ∨ c.KS.reads q → d'.get? q = d.get? q) :
    ∀ i (g : SegOut), gs[i]? = some g →
      let g' : SegOut := if i < k then (g.1, mergedSeg ((mergeMems c.plan p (Pass.bs n c.threads)
        ((Pass.bs n c.threads).length - 1) 0 s' gs).getD i s'.1) g
        (Nat.beq (i + 1) gs.length), g.2.2) else g
      (∃ x : OutHdrs, OutAt d' (slot ob i) x g' ∧ x.seg.seedCtrl.toNat % 16 = 0 ∧
        x.seg.overCtrl.toNat % 16 = 0 ∧ (k ≤ i → x.seg.linkCtrl.toNat % 16 = 0)) ∧
      c.KS.Heap d' (slot ob i) (slot ob i + 288#64) (slot ob i + 560#64) g'.1 g'.2.1 g'.2.2
        (obl i) ∧
      ∃ fx fp ctrl tt cp nch addr, SegFixupsAt d' (slot ob i) g'.2.1 fp ctrl tt cp nch addr fx ∧
        ∀ q, SegFixupsReads (slot ob i) fp ctrl g'.2.1.fixups.size tt.mask cp nch q →
          InRange (slot ob i) outBytes q ∨ InRegions (obl i) q := by
  intro i g hg
  have hi : i < gs.length := (List.getElem?_eq_some_iff.mp hg).1
  have ho := hM.outs i g hg
  dsimp only at ho ⊢
  obtain ⟨⟨x, hO, hx⟩, hH, fx, fp, ctrl, tt, cp, nch, addr, hF, hin⟩ := ho
  exact ⟨⟨x, outAt_keep hi hH hO (hag i hi), hx⟩, heap_keep hi hH (hag i hi), fx, fp, ctrl, tt, cp,
    nch, addr, fixups_keep hi hF hin fun q hq ↦ hag i hi q
      (hq.imp_right .inl), hin⟩

/-! ## `MergeAt`'s uses -/

variable {s t yp : WalkState GPow} {p : Prediction Arg} {n k : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {st st' : MachineState}

/-- **`StreamsOff` for every output**: an output's streams' block (`WalkKit.heap_streams`) and its
seeds' and overlay's tables' (`heap_tabBlk`) are among its own blocks, none the outputs' block. -/
theorem MergeAt.streamsOff [ObPin] {i : Nat} (h : MergeAt c i s t yp p n k es' bl own σ tb st) :
    ∀ j < segmentCount n c.threads, StreamsOff c j st.data.dmem := by
  obtain ⟨s', gs, w, ob, obl, hM⟩ := h.model
  intro j hj
  have hj' : j < gs.length := hM.len ▸ hj
  obtain ⟨-, hH, -⟩ := hM.outs j gs[j] (List.getElem?_eq_getElem hj')
  have e : ∀ {ob' : BitVec 64} {L : Nat}, WordAt st.data.dmem (c.R + 24#64) 8 ob'.toNat →
      WordAt st.data.dmem (c.R + 16#64) 8 L → ob' = ob ∧ L = gs.length := fun h24 h16 ↦
    ⟨BitVec.eq_of_toNat_eq (h24.2.symm.trans hM.base.2), h16.2.symm.trans hM.num.2⟩
  refine ⟨fun ob' L hs len h24 h16 hv x hx ↦ ?_, fun ob' L ctrl mask h24 h16 h1 h2 h0 ↦ ?_,
    fun ob' L ctrl mask h24 h16 h1 h2 h0 ↦ ?_⟩
  · obtain ⟨e1, e2⟩ := e h24 h16
    rw [e1] at hv ⊢
    rw [e2]
    exact hM.held.fresh j hj' x (c.KS.heap_streams _ _ _ _ _ _ _ _ hs len hH hv x hx)
  · obtain ⟨e1, e2⟩ := e h24 h16
    rw [e1] at h1 h2 ⊢
    rw [e2]
    exact hM.held.fresh j hj' _ ((heap_tabBlk hH).1 ctrl mask h1 h2 h0)
  · obtain ⟨e1, e2⟩ := e h24 h16
    rw [e1] at h1 h2 ⊢
    rw [e2]
    exact hM.held.fresh j hj' _ ((heap_tabBlk hH).2 ctrl mask h1 h2 h0)

/-- **`MergeHead k` from `MergeAt`** at 2241, with output `k` next. -/
theorem MergeAt.head [ObPin] (h : MergeAt c 2241 s t yp p n k es' bl own σ tb st)
    (hk : k < segmentCount n c.threads) (h240 : WordAt st.data.dmem (c.R + 240#64) 8 k)
    (h176 : ∀ ob : BitVec 64, WordAt st.data.dmem (c.R + 24#64) 8 ob.toNat →
      WordAt st.data.dmem (c.R + 176#64) 8 (slot ob k).toNat) :
    MergeHead c s t yp p n k es' bl own σ tb st := by
  obtain ⟨s', gs, w, ob, obl, hM⟩ := h.model
  exact ⟨h.base, h.pass, h.passE, h.site, h.slots, h.env, h.fit, h.pred, h.setup, h.bounds,
    ⟨s', gs, w, ob, obl, hM.run, hM.len, hM.len ▸ hk, hM.merged, hM.fits, hM.objs, hM.outs, hM.own,
      hM.held, hM.base, hM.stop, hM.num, h240, h176 ob hM.base⟩, h.ownLive, h.disj, h.objs,
    h.streamsOff k hk⟩

/-- **`MergeAt` across a leaf on frame words it does not name.** -/
theorem MergeAt.leaf [ObPin] (hL : Layout c) {i j : Nat} (h : MergeAt c i s t yp p n k es' bl own σ tb st)
    {W : List (Nat × Nat)} (hW : Below W) (hsl : ∀ o ∈ slotOffs, OffW W o 8)
    (hmw : ∀ o ∈ mergeWords, OffW W o.1 o.2) (hhw : ∀ o ∈ heldW, OffW W o.1 o.2)
    (hat : c.At j st') (hdf : st'.data.df = false)
    (hk : Kept st.data.dmem st'.data.dmem)
    (hs : SameOutside st.data.dmem st'.data.dmem (InWords c W)) :
    MergeAt c j s t yp p n k es' bl own σ tb st' := by
  have hso := h.base.sofar
  obtain ⟨hS, -⟩ := leafW hso hW hk hs
  have fa : ∀ {o m : Nat}, (o, m) ∈ mergeWords → o + m ≤ 2448 →
      AgreeAt st.data.dmem st'.data.dmem (c.R + BitVec.ofNat 64 o) m := fun ho hon ↦
    frameW_agree hso hW hs hon (hmw _ ho)
  have fw : ∀ {o m v : Nat}, WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) m v →
      (o, m) ∈ mergeWords → o + m ≤ 2448 → WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) m v :=
    fun hw ho hon ↦ WordAt.of_agree hw (fa ho hon)
  have bk : ∀ {o m v : Nat}, WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) m v →
      (o, m) ∈ mergeWords → o + m ≤ 2448 → WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) m v :=
    fun hw ho hon ↦ WordAt.of_agree hw fun i hi ↦ (fa ho hon i hi).symm
  have inOwn : ∀ L : List Region, L ⊆ own → ∀ q, InRegions L q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun L hsub q ⟨r, hr, hin⟩ ↦
    hS.safe q (hso.live_safe (h.ownLive r (hsub hr)).1 hin)
  refine ⟨Base.leafW h.base hW hat hdf hk hs, h.pass, h.passE,
    h.site.write hL hso (fun _ hx ↦ .inl (inWords_scratch hso hW hx)) hs hk
      (frameW_agree hso hW hs (o := 64) (k := 8) (by decide) (hsl 64 (by decide))),
    h.slots.imp fun _ hsS ↦ slots_leafW hso hW hs hsl hsS,
    ⟨h.env.1.step hL hso hS, h.env.2.step hS⟩, h.fit, ?_, ?_, ?_, ?_, h.ownLive, h.disj,
    ⟨h.objs.1, fun i hi ↦ hk _ (h.objs.2.1 i hi), fun i hi ↦ hk _ (h.objs.2.2.1 i hi),
      fun i hi ↦ hk _ (h.objs.2.2.2 i hi)⟩⟩
  · obtain ⟨hc, hd, ha, hP, hA, hcs, hds, has, h480, h256, hpo⟩ := h.pred
    have h96 : AgreeAt st.data.dmem st'.data.dmem (c.R + 328#64) 96 :=
      fa (o := 328) (m := 96) (by decide) (by decide)
    refine ⟨hc, hd, ha, hP.agree h96 (fun i hi j hj ↦ ?_) (fun i hi j hj ↦ ?_),
      hA.agree (fun i hi ↦ ?_) (fun i hi j hj ↦ ?_), hcs, hds, has, fw h480 (by decide) (by decide),
      fw h256 (by decide) (by decide), fun ob L h24 h16 ↦ hpo ob L (bk h24 (by decide) (by decide))
        (bk h16 (by decide) (by decide))⟩
    · exact inOwn _ hcs _ (vec_elem_in hP.cursors hi hj)
    · exact inOwn _ hds _ (vec_elem_in hP.dcurs hi hj)
    · have e : c.R + 384#64 + BitVec.ofNat 64 i = c.R + 328#64 + BitVec.ofNat 64 (56 + i) := by
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        exact congrArg (fun x ↦ c.R + BitVec.ofNat 64 x) (by omega)
      rw [e]
      exact h96 _ (by omega)
    · exact inOwn _ has _ (vec_elem_in hA.hdr hi hj)
  · obtain ⟨hnn, h224, h312, h952, h248, h896, h696, h700, h692⟩ := h.setup
    exact ⟨hnn, fw h224 (by decide) (by decide), fw h312 (by decide) (by decide),
      fw h952 (by decide) (by decide), fw h248 (by decide) (by decide),
      fw h896 (by decide) (by decide), fw h696 (by decide) (by decide),
      fw h700 (by decide) (by decide), fw h692 (by decide) (by decide)⟩
  · obtain ⟨bp, h112, h80, hbs, hbo, h424, h72⟩ := h.bounds
    have hbS : ∀ q, InRange bp (8 * (segmentCount n c.threads + 1)) q →
        st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
      hS.safe q (hso.live_safe (h.ownLive _ hbo).1 hq)
    exact ⟨bp, fw h112 (by decide) (by decide), fw h80 (by decide) (by decide),
      fun i hi ↦ WordAt.of_agree (hbs i hi) fun j hj ↦ hbS _ (inRange_off (by omega)),
      hbo, fw h424 (by decide) (by decide), fw h72 (by decide) (by decide)⟩
  · obtain ⟨s', gs, w, ob, obl, hM⟩ := h.model
    refine ⟨s', gs, w, ob, obl, hM.run, hM.len, hM.le, hM.merged, hM.fits,
      hM.objs.step hL hso h.env.1 (fun r hr ↦ hso.live_of_lv (List.mem_append_left _ hr)) hS,
      hM.outs_agree fun i hi q hq ↦ ?_,
      OutsPin.agree hM.held (fa (by decide) (by decide)) (fa (by decide) (by decide))
        (fun r hr ↦ frameW_agree hso hW hs (heldW_le r hr) (hhw r hr))
        (fun i hi ↦ hS.safe _ (hso.obj_safe hL (r := (c.ra, runBytes))
          (by simp [objRegions]) (countsLen_in hi))) inOwn
        (linksKept_of fun i hi ↦ hS.safe _ (hso.obj_safe hL (r := (c.ma, memBytes)) (by simp [objRegions]) (linksW_in hi))), hM.own,
      fw hM.base (by decide) (by decide), fw hM.stop (by decide) (by decide),
      fw hM.num (by decide) (by decide)⟩
    rcases hq with hq | hq | hq | hq
    · exact hS.safe q (hso.live_safe (h.ownLive _ hM.own).1 hq)
    · exact inOwn _ (hM.held.sub i hi) q hq
    · exact hS.safe q (h.env.1.kit_safe (.inl hq))
    · exact hS.safe q (h.env.1.kit_safe (.inr hq))

/-! ## The segments' runs -/

variable {ob : BitVec 64} {pg : Nat → BitVec 64} {obl : Nat → List Region}

/-- **The segments all ran**: every output is `Some`, so the model's runs in order end in `s'` with
the outs `gs`; output `i` holds `gs[i]`, and the objects hold `s'`. -/
theorem ran_segs (hR : Ran c s t yp p n es' bl own σ tb st)
    (hS : RanSegs c yp p n ob pg obl own st.data.dmem)
    (hK : RanKeep c yp p n ob pg obl (c.es0 ++ es') bl own σ tb st.data.dmem)
    (hall : ∀ j < segmentCount n c.threads, ¬ WordAt st.data.dmem (slot ob j) 8 (2 ^ 64 - 1)) :
    ∃ s' gs, RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) ∧
      gs.length = segmentCount n c.threads ∧
      ObjsHeld c σ tb st.data.dmem s' (c.es0 ++ es') bl ∧
      ∀ i (g : SegOut), gs[i]? = some g →
        (∃ x : OutHdrs, OutAt st.data.dmem (slot ob i) x g ∧ x.seg.seedCtrl.toNat % 16 = 0 ∧
          x.seg.overCtrl.toNat % 16 = 0 ∧ x.seg.linkCtrl.toNat % 16 = 0) ∧
        c.KS.Heap st.data.dmem (slot ob i) (slot ob i + 288#64) (slot ob i + 560#64) g.1 g.2.1
          g.2.2 (obl i) ∧
        ∃ fx fp ctrl tt cp nch addr,
          SegFixupsAt st.data.dmem (slot ob i) g.2.1 fp ctrl tt cp nch addr fx ∧
          ∀ q, SegFixupsReads (slot ob i) fp ctrl g.2.1.fixups.size tt.mask cp nch q →
            InRange (slot ob i) outBytes q ∨ InRegions (obl i) q := by
  obtain ⟨v, hv, hyp⟩ := hR.pass
  have hsz : c.plan.prog.size ≤ ProverAsm.Model.Execute.maxIndex := by
    obtain ⟨ph, hsh, -⟩ := hK.keep.env.1.shared
    have := c.K.shared_size _ _ _ _ _ hsh
    unfold ProverAsm.Model.Hints.maxIndex at this
    unfold ProverAsm.Model.Execute.maxIndex
    omega
  -- a `None` is the word `-1`
  have some_of : ∀ {j : Nat} {o : Option SegOut}, j < segmentCount n c.threads →
      SlotAt st.data.dmem (slot ob j) o → o ≠ none := by
    rintro j o hj hsl rfl
    exact hall j hj hsl
  obtain ⟨s', gs, hrun, hlen⟩ := runSegs_some (yp := yp) (ready_of_prep hv.prep) hsz fun j hj ↦ by
    obtain ⟨⟨r, hw, hsl, -⟩, -⟩ := hS.2.2.2.2 j hj
    refine ⟨r, hw, fun e ↦ some_of hj hsl ?_⟩
    rw [e]
    rfl
  obtain ⟨h2, hoff, -⟩ := runSegs_get hrun
  -- the pages hold `s'`'s cells
  have hcell : ∀ k < pageCells * yp.1.pages, CellAt st.data.dmem (cellAddr pg k) (s'.1.cells k) := by
    intro k hk
    by_cases ho : ∃ j < segmentCount n c.threads, p.Owns ((Pass.bs n c.threads).getD j 0)
        ((Pass.bs n c.threads).getD (j + 1) 0) k
    · obtain ⟨j, hj, ho⟩ := ho
      obtain ⟨⟨r, hw, -, hcl, -⟩, -⟩ := hS.2.2.2.2 j hj
      obtain ⟨x, g, hx, -, hxc⟩ := runSegs_walk (ready_of_prep hv.prep) hsz hrun hj hw
      rw [hxc k ho]
      exact hcl x g hx k ho
    · rw [hoff.1 k ?_]
      · exact hK.rest k hk fun j hj h ↦ ho ⟨j, hj, h⟩
      · rintro ⟨j, -, hj, hc⟩
        have hjs : j < segmentCount n c.threads := by
          have hl : j + 1 < (bounds n (segmentCount n c.threads)).length := hj
          rw [bounds_length] at hl
          omega
        refine ho ⟨j, hjs, ?_⟩
        have := segCells_owns (ready_of_prep hv.prep) hjs hc
        unfold Pass.bs
        rw [bounds_getD hjs.le, bounds_getD (Nat.succ_le_of_lt hjs)]
        exact this
  have hpast : ∀ k, pageCells * yp.1.pages ≤ k → s'.1.cells k = Cell.unwritten := by
    intro k hk
    rw [hoff.1 k ?_]
    · exact hK.past k hk
    · rintro ⟨j, -, hj, hc⟩
      have hjs : j < segmentCount n c.threads := by
        have hl : j + 1 < (bounds n (segmentCount n c.threads)).length := hj
        rw [bounds_length] at hl
        omega
      have ho := segCells_owns (ready_of_prep hv.prep) hjs hc
      have := hv.owns_lt hyp hjs (k := k) (by
        unfold Pass.bs
        rw [bounds_getD hjs.le, bounds_getD (Nat.succ_le_of_lt hjs)]
        exact ho)
      omega
  have hs' : withCells yp s'.1.cells = s' :=
    Prod.ext (congrArg (fun m : Mem GPow ↦ { m with cells := s'.1.cells }) hoff.2).symm h2.symm
  have hobj := hK.objs s'.1.cells hcell hpast
  rw [hs'] at hobj
  refine ⟨s', gs, hrun, hlen, hobj, fun i g hg ↦ ?_⟩
  have hi : i < segmentCount n c.threads := hlen ▸ (List.getElem?_eq_some_iff.mp hg).1
  obtain ⟨⟨r, hw, hsl, -, hhp, -⟩, r', hw', hfx⟩ := hS.2.2.2.2 i hi
  obtain ⟨x, g', hx, hg', -⟩ := runSegs_walk (ready_of_prep hv.prep) hsz hrun hi hw
  obtain rfl : g' = g := Option.some.inj (hg'.symm.trans hg)
  have hm : (segOut (segMachine c.plan) r).map (·.2) = some g' := by rw [hx]; rfl
  rw [hm] at hsl
  obtain ⟨x0, hO⟩ := hsl
  have hH := (hhp g' hm).1
  rw [ProverAsm.Model.Segments.Walk.det hw' hw] at hfx
  exact ⟨outAt_aligned hO hH, hH, hfx g' hm⟩

/-- **A segment failed**: an output is `None`, so the dispatch is `none`; and the pages hold some
memory, the objects its state. -/
theorem ran_failed (hR : Ran c s t yp p n es' bl own σ tb st)
    (hS : RanSegs c yp p n ob pg obl own st.data.dmem)
    (hK : RanKeep c yp p n ob pg obl (c.es0 ++ es') bl own σ tb st.data.dmem) {j : Nat}
    (hj : j < segmentCount n c.threads)
    (hnone : WordAt st.data.dmem (slot ob j) 8 (2 ^ 64 - 1)) :
    Failed c p n yp ∧
      ∃ f : Nat → Cell, ObjsHeld c σ tb st.data.dmem (withCells yp f) (c.es0 ++ es') bl := by
  obtain ⟨v, hv, -⟩ := hR.pass
  constructor
  · have hsz : c.plan.prog.size ≤ ProverAsm.Model.Execute.maxIndex := by
      obtain ⟨ph, hsh, -⟩ := hK.keep.env.1.shared
      have := c.K.shared_size _ _ _ _ _ hsh
      unfold ProverAsm.Model.Hints.maxIndex at this
      unfold ProverAsm.Model.Execute.maxIndex
      omega
    obtain ⟨⟨r, hw, -, -, hhp, -⟩, -⟩ := hS.2.2.2.2 j hj
    refine .inl (runSegs_none (ready_of_prep hv.prep) hsz hj hw ?_)
    cases ho : segOut (segMachine c.plan) r with
    | none => rfl
    | some y =>
      -- a `Some`'s first word is a capacity below `2 ^ 63`
      obtain ⟨-, u, hu, hlt⟩ := hhp y.2 (by rw [ho]; rfl)
      have : u = 2 ^ 64 - 1 := hu.2.symm.trans hnone.2
      omega
  · have hex : ∀ k, ∃ y : Cell, (k < pageCells * yp.1.pages →
        CellAt st.data.dmem (cellAddr pg k) y) ∧ (pageCells * yp.1.pages ≤ k → y = Cell.unwritten) := by
      intro k
      by_cases hk : k < pageCells * yp.1.pages
      · by_cases ho : ∃ j < segmentCount n c.threads, p.Owns ((Pass.bs n c.threads).getD j 0)
            ((Pass.bs n c.threads).getD (j + 1) 0) k
        · obtain ⟨j, hj, ho⟩ := ho
          obtain ⟨⟨_, -, -, -, -, -, -, hown, -⟩, -⟩ := hS.2.2.2.2 j hj
          obtain ⟨y, hy⟩ := hown k ho
          exact ⟨y, fun _ ↦ hy, fun h ↦ absurd hk (Nat.not_lt.mpr h)⟩
        · exact ⟨_, fun _ ↦ hK.rest k hk fun j hj h ↦ ho ⟨j, hj, h⟩,
            fun h ↦ absurd hk (Nat.not_lt.mpr h)⟩
      · exact ⟨_, fun h ↦ absurd h hk, fun _ ↦ rfl⟩
    choose f hf using hex
    exact ⟨f, hK.objs f (fun k hk ↦ (hf k).1 hk) fun k hk ↦ (hf k).2 hk⟩

/-! ## Part (d) -/

/-- A `Vec` whose block is live has fewer than `2 ^ 60` eight-byte elements. -/
theorem vec8_small (h : Sofar c σ lv tb d) {a : BitVec 64} {hv : VecHdr} {len : Nat}
    (hA : VecHdrAt d a hv len) (hl : ∀ b ∈ hv.block 8, b ∈ σ.live) : len < 2 ^ 60 := by
  have hle := hA.2.2.2
  by_cases h0 : hv.cap = 0
  · rw [h0] at hle
    exact Nat.lt_of_le_of_lt hle (by decide)
  · have hb : (hv.ptr, 8 * hv.cap.toNat) ∈ hv.block 8 := by
      unfold VecHdr.block
      rw [ite_eq_right h0]
      exact List.mem_cons_self
    have := (h.apart.2.2 _ (hl _ hb)).2.2.2.1
    dsimp only at this
    omega

/-- **An output's first word at `Ran`**: `-1` (`None`, which owns no block) or a capacity. -/
theorem ran_first {d : DataMem} (hS : RanSegs c yp p n ob pg obl own d) {j : Nat}
    (hj : j < segmentCount n c.threads) :
    (WordAt d (slot ob j) 8 (2 ^ 64 - 1) ∧ obl j = []) ∨ ∃ v, WordAt d (slot ob j) 8 v ∧ v < 2 ^ 63 := by
  obtain ⟨⟨r, -, hsl, -, hhp, hnil, -⟩, -⟩ := hS.2.2.2.2 j hj
  cases ho : (segOut (segMachine c.plan) r).map (·.2) with
  | none =>
    rw [ho] at hsl
    exact .inl ⟨hsl, hnil ho⟩
  | some y => exact .inr (hhp y ho).2

/-- **An output that is `Some` holds its walk's rows.** -/
theorem ran_rows {d : DataMem} (hS : RanSegs c yp p n ob pg obl own d) {j : Nat}
    (hj : j < segmentCount n c.threads) (hn : ¬ WordAt d (slot ob j) 8 (2 ^ 64 - 1)) :
    OutRowsRan c.plan yp p (Pass.bs n c.threads) j (slot ob j) (obl j) d := by
  obtain ⟨⟨r, -, hsl, -, -, -, -, -, hrows⟩, -⟩ := hS.2.2.2.2 j hj
  cases ho : (segOut (segMachine c.plan) r).map (·.2) with
  | none =>
    rw [ho] at hsl
    exact (hn hsl).elim
  | some y => exact hrows y ho

/-- **What directives 2131 to 2240 read, at `Ran`** (`InPre`). -/
theorem ran_inPre (hR : Ran c s t yp p n es' bl own σ tb st)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads))
    (hS : RanSegs c yp p n ob pg obl own st.data.dmem)
    (hK : RanKeep c yp p n ob pg obl (c.es0 ++ es') bl own σ tb st.data.dmem) {hc hd : VecHdr}
    (hP : PredAt st.data.dmem (c.R + 328#64) hc hd p) (hcs : hc.block 8 ⊆ own) :
    InPre c (segmentCount n c.threads) p.at2.cursors.length p.dcur.length ob hc.ptr hd.ptr
      p.at2.fp p.at2.nextFree p.stride p.dnf st := by
  have hso := hR.base.sofar
  have hG := hK.keep
  obtain ⟨v, hv, -⟩ := hR.pass
  have h2 : 2 ≤ segmentCount n c.threads := (ProverAsm.Model.Segments.prep_segs hv.prep).1
  obtain ⟨-, -, h80, -⟩ := hG.bounds
  have e : ∀ a b : Nat, c.R + BitVec.ofNat 64 a + BitVec.ofNat 64 b = c.R + BitVec.ofNat 64 (a + b) :=
    fun a b ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsmall : min p.at2.cursors.length p.dcur.length < 2 ^ 60 :=
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _)
      (vec8_small hso hP.cursors fun b hb ↦ (hR.ownLive _ (hcs hb)).1)
  refine ⟨hR.base.at', hR.base.df, hbx, by omega, ⟨hG.objs.2.1, hG.objs.1.1 (c.R - 8#64, 2456) (by simp)⟩,
    hG.segs, hG.outVec, h80, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hsmall, ⟨?_, ?_, ?_, ?_⟩, hS.2.2.1, ?_⟩
  · have := hP.cursors.2.1
    rw [e 328 8] at this
    exact this
  · have := hP.cursors.2.2.1
    rw [e 328 16] at this
    exact this
  · have := hP.dcurs.2.1
    rw [e 328 32, e (328 + 32) 8] at this
    exact this
  · have := hP.dcurs.2.2.1
    rw [e 328 32, e (328 + 32) 16] at this
    exact this
  · have := hP.fp
    rw [e 328 24] at this
    exact this
  · have := hP.nextFree
    rw [e 328 28] at this
    exact this
  · have := hP.stride
    rw [e 328 88] at this
    exact this
  · have := hP.dnf
    rw [e 328 92] at this
    exact this
  · have hD := hG.objs.1.2
    rw [List.append_assoc, List.pairwise_append] at hD
    exact hD.2.2 _ List.mem_cons_self _ (List.mem_append_right _ hG.out)

/-- **Part (d), every output `Some`**: from `Ran` (2131), with what the dispatch kept (`RanKeep`)
and RBX the outputs' bytes, to the merge of output `0` (2241): `MergeAt` with none merged, and so
`MergeHead 0`.

The walk is `headInWalk` (`Merge.InWalk`). Open hypothesis: the merge's words fit (`hF`, `Fits`:
`Model/Segments/CountBound` and `MAX_STEPS`). -/
theorem headIn [ObPin] (hL : Layout c) (hW : HeadInWalk c)
    (hR : Ran c s t yp p n es' bl own σ tb st)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads))
    (hS : RanSegs c yp p n ob pg obl own st.data.dmem)
    (hK : RanKeep c yp p n ob pg obl (c.es0 ++ es') bl own σ tb st.data.dmem)
    (hF : ∀ s' gs, RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
      Fits s'.1 s'.2.1 gs)
    (hC : RanCounts c ob (segmentCount n c.threads) st.data.dmem) (hpin : ObPin.holds ob)
    (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem)
    (hln : ObPin.links → ExecOnce.LinksStatic st.data.dmem c.ma)
    (hall : ∀ j < segmentCount n c.threads, ¬ WordAt st.data.dmem (slot ob j) 8 (2 ^ 64 - 1)) :
    Eventually (step1 Host.exe) (fun st' ↦ MergeAt c 2241 s t yp p n 0 es' bl own σ tb st' ∧
      MergeHead c s t yp p n 0 es' bl own σ tb st') st := by
  have hso := hR.base.sofar
  have hG := hK.keep
  obtain ⟨v, hv, -⟩ := hR.pass
  have h2 : 2 ≤ segmentCount n c.threads := (ProverAsm.Model.Segments.prep_segs hv.prep).1
  obtain ⟨hc, hd, ha, hP, hA, hcs, hds, has, hne⟩ := hG.pred
  obtain ⟨bp, h112, h80, hbs, hbo, -⟩ := hG.bounds
  have lvO : ∀ {b : Region}, b ∈ own → b ∈ σ.live := fun hb ↦ (hR.ownLive _ hb).1
  have hsmall : min p.at2.cursors.length p.dcur.length < 2 ^ 60 :=
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (vec8_small hso hP.cursors fun b hb ↦ lvO (hcs hb))
  obtain ⟨s', gs, hrun, hlen, hobj, houts⟩ := ran_segs hR hS hK hall
  have hpre := ran_inPre hR hbx hS hK hP hcs
  have hsome : ∀ j < segmentCount n c.threads, ∃ v, WordAt st.data.dmem (slot ob j) 8 v ∧
      v < 2 ^ 63 := fun j hj ↦ (ran_first hS hj).resolve_left fun h ↦ hall j hj h.1
  refine (hW _ _ _ _ _ _ _ _ _ _ st hpre hsome).mono fun st' hQ ↦ ?_
  have hWb : Below inW := by decide
  obtain ⟨hSt, -⟩ := leafW hso hWb hQ.kept hQ.same
  have fa : ∀ {o m : Nat}, o + m ≤ 2448 → OffW inW o m →
      AgreeAt st.data.dmem st'.data.dmem (c.R + BitVec.ofNat 64 o) m := fun hon hav ↦
    frameW_agree hso hWb hQ.same hon hav
  have fw : ∀ {o m v : Nat}, WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) m v → o + m ≤ 2448 →
      OffW inW o m → WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) m v := fun hw hon hav ↦
    WordAt.of_agree hw (fa hon hav)
  have inOwn : ∀ L : List Region, L ⊆ own → ∀ q, InRegions L q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun L hsub q ⟨r, hr, hin⟩ ↦
    hSt.safe q (hso.live_safe (lvO (hsub hr)) hin)
  obtain ⟨q24, q104, q16, q192⟩ := hQ.outs
  have hM : MergeAt c 2241 s t yp p n 0 es' bl own σ tb st' := by
    refine ⟨Base.leafW hR.base hWb hQ.at' hQ.df hQ.kept hQ.same, hR.pass, hR.passE,
      hsi.write hL hso (fun _ hx ↦ .inl (inWords_scratch hso hWb hx)) hQ.same hQ.kept
        (fa (o := 64) (m := 8) (by decide) (by decide)),
      hR.slots.imp fun _ hsS ↦ slots_leafW hso hWb hQ.same (by decide) hsS,
      ⟨hG.env.1.step hL hso hSt, hG.env.2.step hSt⟩, hG.fit, ?_, ⟨hsmall, hQ.setup⟩, ?_, ?_,
      hR.ownLive, hG.disj, ⟨hG.objs.1, fun i hi ↦ hQ.kept _ (hG.objs.2.1 i hi),
        fun i hi ↦ hQ.kept _ (hG.objs.2.2.1 i hi), fun i hi ↦ hQ.kept _ (hG.objs.2.2.2 i hi)⟩⟩
    · refine ⟨hc, hd, ha, hP.agree (fa (by decide) (by decide)) (fun i hi j hj ↦ ?_)
        (fun i hi j hj ↦ ?_), hA.agree (fa (by decide) (by decide)) (fun i hi j hj ↦ ?_),
        hcs, hds, has, hQ.ptrs.1, hQ.ptrs.2, fun ob' L h24 h16 x hx ↦ ?_⟩
      · exact inOwn _ hcs _ (vec_elem_in hP.cursors hi hj)
      · exact inOwn _ hds _ (vec_elem_in hP.dcurs hi hj)
      · exact inOwn _ has _ (vec_elem_in hA.hdr hi hj)
      · obtain rfl : ob' = ob := BitVec.eq_of_toNat_eq (h24.2.symm.trans q24.2)
        obtain rfl : L = segmentCount n c.threads := h16.2.symm.trans q16.2
        exact hne x (List.mem_append_left _ hx)
    · have hbS : ∀ q, InRange bp (8 * (segmentCount n c.threads + 1)) q →
          st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
        hSt.safe q (hso.live_safe (lvO hbo) hq)
      exact ⟨bp, fw h112 (by decide) (by decide), fw h80 (by decide) (by decide),
        fun i hi ↦ WordAt.of_agree (hbs i hi) fun j hj ↦ hbS _ (inRange_off (by omega)),
        hbo, hQ.last, fw hG.segs (by decide) (by decide)⟩
    · have hbl : ∀ r ∈ bl, r ∈ σ.live := fun r hr ↦ hso.live_of_lv (List.mem_append_left _ hr)
      have hob : (ob, outBytes * gs.length) ∈ own := by rw [hlen]; exact hS.1
      have hheld : OutsHeld c yp own ob obl gs.length st'.data.dmem := by
        obtain ⟨hg, hgA, hgs, hgo⟩ := hK.tableOff
        rw [hlen]
        refine ⟨hS.2.1, hK.fresh, hK.apart, hK.kitOff, ⟨hg, hgA.of_agree fun q hq ↦ ?_, hgs, hgo⟩,
          q192, hK.held.imp fun _ ⟨buf, hH, e⟩ ↦ ⟨buf, hH.agree (fun r hr ↦ fa (heldW_le r hr)
            ((by decide : ∀ r ∈ heldW, OffW inW r.1 r.2) r hr))
            (fun i hi ↦ hSt.safe _ (hso.obj_safe hL (r := (c.ra, runBytes)) (by simp [objRegions])
              (countsLen_in hi))) (inOwn _ hH.table_sub), e⟩, ?_⟩
        swap
        · obtain ⟨m, h1, h2⟩ := hC
          refine ⟨m, h1.of_agree fun i hi ↦ hSt.safe _ (hso.obj_safe hL (r := (c.ra, runBytes))
            (by simp [objRegions]) (countsLen_in hi)), fun i hi ↦ (h2 i hi (hall i hi)).of_agree fun k hk ↦
              inOwn [(ob, outBytes * segmentCount n c.threads)]
                (fun _ hb ↦ List.mem_singleton.mp hb ▸ hS.1) _
                ⟨_, List.mem_singleton_self _, ?_⟩⟩
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact slot_in hi (show 40 + k < 584 by omega)
        rcases hq with hq | hq
        · obtain ⟨i, hi, rfl⟩ := InRange.exists hq
          exact fa (o := 1744) (m := gpowBytes) (by decide) (by decide) i hi
        · exact inOwn _ hgs q hq
      have hrows : OutsPin c yp p n own ob obl gs.length st'.data.dmem :=
        ⟨⟨hheld, fun i hi ↦ (ran_rows hS (hlen ▸ hi) (hall i (hlen ▸ hi))).keep fun q hq ↦ hq.elim
          (fun hq ↦ hSt.safe q (hso.live_safe (lvO hob) (slot_sub hi hq)))
          fun hq ↦ inOwn _ (hS.2.1 i (hlen ▸ hi)) q hq⟩, hpin,
          fun hk ↦ (hln hk).kept (linksKept_of fun i hi ↦ hSt.safe _ (hso.obj_safe hL (r := (c.ma, memBytes)) (by simp [objRegions]) (linksW_in hi)))⟩
      refine ⟨s', gs, s', ob, obl, hrun, hlen, Nat.zero_le _, rfl, hF s' gs hrun,
        hobj.step hL hso hG.env.1 hbl hSt, fun i g hg ↦ ?_, hrows, hob, q24,
        by rw [hlen]; exact q104, by rw [hlen]; exact q16⟩
      have hi : i < gs.length := (List.getElem?_eq_some_iff.mp hg).1
      obtain ⟨⟨x, hO, hx1, hx2, hx3⟩, hH, fx, fp, ctrl, tt, cp, nch, addr, hFx, hin⟩ := houts i g hg
      have hag : ∀ q, InRange ob (outBytes * gs.length) q ∨ InRegions (obl i) q ∨
          InRegions c.KS.ro q ∨ c.KS.reads q → st'.data.dmem.get? q = st.data.dmem.get? q := by
        rintro q (hq | hq | hq | hq)
        · exact hSt.safe q (hso.live_safe (lvO hob) hq)
        · exact inOwn _ (hS.2.1 i (hlen ▸ hi)) q hq
        · exact hSt.safe q (hG.env.1.kit_safe (.inl hq))
        · exact hSt.safe q (hG.env.1.kit_safe (.inr hq))
      dsimp only
      rw [ite_eq_right (Nat.not_lt_zero i)]
      exact ⟨⟨x, outAt_keep hi hH hO hag, hx1, hx2, fun _ ↦ hx3⟩, heap_keep hi hH hag, fx, fp, ctrl,
        tt, cp, nch, addr, fixups_keep hi hFx hin fun q hq ↦ hag q
          (hq.imp_right .inl), hin⟩
  refine ⟨hM, hM.head (by omega) hQ.next.1 fun ob' h24 ↦ ?_⟩
  have eo : ob' = ob := BitVec.eq_of_toNat_eq (h24.2.symm.trans q24.2)
  have e0 : slot ob 0 = ob := by
    unfold slot
    rw [Nat.mul_zero]
    exact BitVec.add_zero _
  rw [eo, e0]
  exact hQ.next.2

/-- **Part (d)**: from `Ran` (2131), with what the dispatch kept, to the merge of output `0` (2241)
or, a segment having failed, to `Fail` (4355), the dispatch `none` (`ran_failed`), the `Mem` holding
some memory. -/
theorem ran_next [ObPin] (hL : Layout c) (hW : HeadInWalk c) (hD : HeadInDrop c)
    (hR : Ran c s t yp p n es' bl own σ tb st)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads))
    (hS : RanSegs c yp p n ob pg obl own st.data.dmem)
    (hK : RanKeep c yp p n ob pg obl (c.es0 ++ es') bl own σ tb st.data.dmem)
    (hF : ∀ s' gs, RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
      Fits s'.1 s'.2.1 gs)
    (hC : RanCounts c ob (segmentCount n c.threads) st.data.dmem) (hpin : ObPin.holds ob)
    (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem)
    (hln : ObPin.links → ExecOnce.LinksStatic st.data.dmem c.ma) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨
      (MergeAt c 2241 s t yp p n 0 es' bl own σ tb st' ∧
        MergeHead c s t yp p n 0 es' bl own σ tb st') ∨
      ∃ own' σ', own' ⊆ own ∧ Fail c s t yp p n es' bl own' σ' tb st') st := by
  by_cases hall : ∀ j < segmentCount n c.threads,
      ¬ WordAt st.data.dmem (slot ob j) 8 (2 ^ 64 - 1)
  · exact (headIn hL hW hR hbx hS hK hF hC hpin hsi hln hall).mono fun _ h ↦ .inr (.inl h)
  · push Not at hall
    obtain ⟨j, hj, hn⟩ := hall
    obtain ⟨hfail, f, hobj⟩ := ran_failed hR hS hK hj hn
    refine (hD hR hsi hbx hS hK hobj ⟨j, hj, hn⟩).mono fun st' h ↦ ?_
    rcases h with h | ⟨own', σ', hsub, hsite, hl, w, es'', h⟩
    · exact .inl h
    · exact .inr (.inr ⟨own', σ', hsub, h.base, hR.pass, hR.passE, h.slots, hfail, h.env,
        ⟨w, es'', h.objs⟩, h.ownLive, h.disj, h.held, hsite,
        fun hk ↦ (hln hk).kept hl⟩)

end

#guard_axioms ran_segs

#guard_axioms ran_failed

#guard_axioms headIn

#guard_axioms ran_next

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
