module

public import ProverX64V3Clmul.Execute.SegWalk.RunIn
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Confined
public import ProverX64V3Clmul.Execute.SegWalk.Step
public import ProverX64V3Clmul.Execute.SegWalk.Swap
public import Bridge.ProverAsm.Statement.RawVec

/-!
# `walk::<Segment>` under a run (x86-64): the callees' contracts

Each `XSpec` of `Callees.lean` under the run `E`: `XE`, with the same precondition and postcondition, and beside the precondition the bytes that the callee takes.
A function on the segment takes `SegIn` (its stack, the segment's machine; the segment's blocks are live), and the result's bytes if it has one; `grow_one` takes its
stack and the `RawVecInner`. `HIn.segIn` gives `SegIn` at a handler's call, `XE.of_seq` the contract for the program's own run.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (Fault heapBaseS inK)
open ProverAsm.Model.Segments (Segment SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The bytes that a call on the segment's machine `s` at `sa` takes** (`SegCallPre`), in the tables `h`: its stack, the segment, its own and read cells, the page
table, the g-power table, the read-only data. The segment's blocks are live (`RunCfg.Ok.live`). -/
structure SegIn [Kraken.Labels] (E : RunCfg) (S : Nat) (sa : BitVec 64) (h : SegHdrs) (s : SegMem GPow) (pg : Nat → BitVec 64) (pgt ga : BitVec 64) (n : Nat)
    (gh : GPowHdr) (m : MachineData) : Prop where
  stk : E.OnStk S m
  seg : Owns E (InRange sa segBytes)
  own : Owns E (OwnCells s.seg pg n)
  cells : ∀ k < pageCells * n, segReads s.seg k = true → Reads E (InRange (cellAddr pg k) cellBytes)
  pgt : Reads E (InRange pgt (8 * n))
  ga : Reads E (InRange ga gpowBytes)
  gblocks : Reads E (InRegions (gh.blocks s.mem.g))
  /-- The static empty groups of the segment's tables. -/
  empty : ∀ e ∈ emptyCtrls h, Reads E (InRange e 16)
  consts : Reads E ConstByte
  pools : Reads E (InRegions walkRo)
  /-- Frozen bytes are the g-power table's blocks, or `bounded_dlog`'s table once it is published. -/
  frozen : FrozenIsTable E (InRegions (gh.blocks s.mem.g))
  /-- Each own cell is in the page table, so no lookup of its page panics. -/
  paged : ∀ k, segOwn s.seg k = true → k < pageCells * n

/-- **`Segment::over`'s contract under the run `E`** (`OverSpec`). -/
def OverE [Host] (E : RunCfg) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h (s : SegMem GPow) pg pgt ga n gh tb, E.SpecStop (Kraken.label! overLabel)
    (fun m ↦ SegCallPre rt S σ (reg m .rdi) h s pg pgt ga n gh tb m ∧ SegIn E S (reg m .rdi) h s pg pgt ga n gh m)
    (fun m m' ↦ let r := s.over (u32Arg m .rsi)
      SegCallPost rt S σ (reg m .rdi) h s pg pgt ga n gh tb r.2 (fun _ ↦ False)
        (fun h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
          h'.x.over.key i = u32Arg m .rsi ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
          CellAt m'.dmem (reg m' .rax) r.1) m m')

/-- **`Segment::spread`'s contract under the run `E`** (`SpreadSpecIn`); the word at RDX is the run's to read, and the segment's lists have room. -/
def SpreadE [Host] (E : RunCfg) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h (s : SegMem GPow) pg pgt ga n gh tb (v : LeanVM.Parameters.E) (m : MachineData),
    (SegCallPre rt S σ (reg m .rdi) h s pg pgt ga n gh tb m ∧ SpreadArgs σ m S (reg m .rdi) ga pgt n pg h s gh tb v) ∧
      SegIn E S (reg m .rdi) h s pg pgt ga n gh m ∧ Reads E (InRange (reg m .rdx) 24) ∧ Room E s 1 1 →
    Eventually E.tr (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      SegCallPost rt S σ (reg m .rdi) h s pg pgt ga n gh tb (s.spread (u32Arg m .rsi) v)
        (fun _ ↦ False) (fun _ _ ↦ True) m st.data) ∨ E.Stp st) ⟨m, Kraken.label! spreadLabel⟩

/-- **`Segment::link`'s contract under the run `E`** (`LinkSpec`), the segment's lists with room. -/
def LinkE [Host] (E : RunCfg) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h (s : SegMem GPow) pg pgt ga n gh tb, E.SpecStop (Kraken.label! linkLabel)
    (fun m ↦ SegCallPre rt S σ (reg m .rdi) h s pg pgt ga n gh tb m ∧ SegIn E S (reg m .rdi) h s pg pgt ga n gh m ∧ Room E s 1 1)
    (fun m m' ↦ SegCallPost rt S σ (reg m .rdi) h s pg pgt ga n gh tb
      (s.link (u32Arg m .rsi) (u32Arg m .rdx)) (fun _ ↦ False) (fun _ _ ↦ True) m m')

/-- **`heap_base`'s contract under the run `E`** (`HeapBaseSpec`), of a sound cache, which the cache's insert asks, the segment's lists with room. -/
def HeapBaseE [Host] (E : RunCfg) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h (s : SegMem GPow) pg pgt ga n gh tb, E.SpecStop (Kraken.label! heapBaseLabel)
    (fun m ↦ (SegCallPre rt S σ (reg m .rsi) h s pg pgt ga n gh tb m ∧
      SegOutOk σ m S (reg m .rsi) ga pgt n pg h gh s.mem.g tb (reg m .rdi) faultBytes) ∧
      SegIn E S (reg m .rsi) h s pg pgt ga n gh m ∧ Owns E (InRange (reg m .rdi) faultBytes) ∧ CacheSound s ∧ Room E s 1 1)
    (fun m m' ↦
      let post (s' : SegMem GPow) (ret : MachineData → Prop) :=
        SegCallPost rt S σ (reg m .rsi) h s pg pgt ga n gh tb s' (InRange (reg m .rdi) faultBytes)
          (fun _ ↦ ret) m m'
      match heapBaseS (M := SegMem GPow) (u32Arg m .rdx) s with
      | .ok (b, s') => post s' fun m' ↦
          WordAt m'.dmem (reg m .rdi) 4 (2 ^ 32 - 1) ∧ WordAt m'.dmem (reg m .rdi + 4#64) 4 b
      | .error _ => ∃ s', s'.seg.rows = s.seg.rows ∧ s'.seg.own = s.seg.own ∧
          post s' fun m' ↦ ∃ t, WordAt m'.dmem (reg m .rdi) 4 t ∧ (t = 2 ∨ t = 3))

/-- **`{closure#17}`'s contract under the run `E`** (`ReadKSpec`), the segment's lists with room. -/
def ReadKE [Host] (E : RunCfg) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h (s : SegMem GPow) pg pgt ga n gh tb, E.SpecStop (Kraken.label! readKLabel)
    (fun m ↦ (SegCallPre rt S σ (reg m .rsi) h s pg pgt ga n gh tb m ∧
      SegOutOk σ m S (reg m .rsi) ga pgt n pg h gh s.mem.g tb (reg m .rdi) faultBytes ∧
      s.seg.nbump + 1 < 2 ^ 8 ∧ (s.slot (u32Arg m .r8)).1.count + 1 < 2 ^ 32) ∧
      SegIn E S (reg m .rsi) h s pg pgt ga n gh m ∧ Owns E (InRange (reg m .rdi) faultBytes) ∧ Room E s 1 1)
    (fun m m' ↦ let r := s.read (u32Arg m .r8)
      SegCallPost rt S σ (reg m .rsi) h s pg pgt ga n gh tb r.2.2 (InRange (reg m .rdi) faultBytes)
        (fun _ m' ↦ match inK r.1 with
          | .ok k => WordAt m'.dmem (reg m .rdi) 4 (2 ^ 32 - 1) ∧
              WordAt m'.dmem (reg m .rdi + 8#64) 8 k.lane.toNat ∧
              WordAt m'.dmem (reg m .rdi + 16#64) 4 r.2.1
          | .error _ => WordAt m'.dmem (reg m .rdi) 4 2) m m')

/-- **What `grow_one` on the `RawVecInner` `h` of elements of `size` bytes takes** beside its block, which is live: its stack, the 16 bytes at RDI, nothing
frozen in what it may write. -/
structure GrowIn [Kraken.Labels] (E : RunCfg) (σ : RtState) (S size : Nat) (h : VecHdr) (m : MachineData) : Prop where
  stk : E.OnStk S m
  hdr : Owns E (InRange (reg m .rdi) 16)
  thaw : Thaw E σ S m fun q ↦ InRange (reg m .rdi) 16 q ∨ InRegions (h.block size) q
  /-- The new layout is valid, if the run needs it: then a failed allocation is the only stop. -/
  fit : AnyStop E ∨ ProverX64V3Clmul.Runtime.GrowFits size h

/-- **The contract of `grow_one`'s copy `sym` under the run `E`** (`GrowOneSpecFor`, `GrowIn`). -/
def GrowOneE [Host] (E : RunCfg) (sym : Label) (size align : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, E.SpecStop (Kraken.label! sym) (fun m ↦ GrowOnePreFor size rt S σ h m ∧ GrowIn E σ S size h m)
    (GrowOnePostFor size align rt S σ h)

end

public section

variable {E : RunCfg} {z : HCtx}

/-- **The frame stays data memory over a step**: it is not the runtime's and none of the tables' blocks. -/
theorem FrameOk.mapped_step [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {R sa : BitVec 64}
    {h h' : SegHdrs} {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr} {tb tb' : Option GPowHdr} {W : BitVec 64 → Prop}
    {m m' : MachineData} (F : FrameOk σ m.dmem R sa h s pg pgt ga n gh tb) (D : Disjoint (segRegions sa ga pgt n pg h gh s.mem.g))
    (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m m') {p : BitVec 64} (hp : InRange (frameReg R).1 (frameReg R).2 p) :
    (m'.dmem.get? p).isSome :=
  hs.frame.kept_at (mapped_byte F.mapped hp) (F.notOwned p ⟨_, List.mem_singleton_self _, hp⟩) fun ⟨_, hb, hin⟩ ↦
    ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' F.noWrap (D.1 _ (mem_segRegions hb)) (F.seg _ (mem_segRegions hb)) hp hin

/-- **No byte of the segment's blocks is frozen.** -/
theorem SegIn.not_frozen [Kraken.Labels] {S : Nat} {sa : BitVec 64} {h h' : SegHdrs} {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
    {gh : GPowHdr} {m : MachineData} (hin : SegIn E S sa h s pg pgt ga n gh m) {σ : RtState} {d : DataMem} {tb : Option GPowHdr}
    (H : SegHeld σ d sa h' s' pg pgt ga n gh tb) (hg : s'.mem.g = s.mem.g) {b : Region} (hb : b ∈ h'.blocks) {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬ E.Frozen d q :=
  SegHeld.not_frozen H (hg ▸ hin.frozen) hb hq

/-- **A block of the segment's tables is the run's.** -/
theorem SegIn.has_block [Host] {S : Nat} {sa : BitVec 64} {h h' : SegHdrs} {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
    {gh : GPowHdr} {m : MachineData} (hin : SegIn E S sa h s pg pgt ga n gh m) (hE : E.Ok) {σ : RtState} {d : DataMem} {tb : Option GPowHdr}
    (hinv : E.rt.Inv σ d) (hla : LiveApart σ d) (H : SegHeld σ d sa h' s' pg pgt ga n gh tb) (hg : s'.mem.g = s.mem.g) {b : Region} (hb : b ∈ h'.blocks) : Has E d b.1 b.2 :=
  has_live hE hinv hla (H.live b hb).1 fun _ hq ↦ hin.not_frozen H hg hb hq

/-- **What a call on the segment takes at a handler's call**, RSP at the frame's return slot, the machine a step later. -/
theorem HIn.segIn [Kraken.Labels] (h : HIn E z) {m : MachineData} (hr : rspOf m = z.R - 8#64) {h' : SegHdrs} {s' : SegMem GPow}
    (hown : s'.seg.own = z.s.seg.own) (hrd : segReads s'.seg = segReads z.s.seg) (hg : s'.mem.g = z.s.mem.g) (he : ∀ e ∈ emptyCtrls h', e ∈ emptyCtrls z.h) :
    SegIn E z.S z.sa h' s' z.pg z.pgt z.ga z.n z.gh m where
  stk := h.onStk hr
  seg := h.seg
  own := by
    have : OwnCells s'.seg z.pg z.n = OwnCells z.s.seg z.pg z.n := by
      funext p
      unfold OwnCells segOwn
      rw [hown]
    rw [this]
    exact h.own
  cells := by rw [hrd]; exact h.cells
  pgt := h.pgt
  ga := h.ga
  gblocks := by rw [hg]; exact h.gblocks
  empty e hm := h.empty e (he e hm)
  consts := h.consts
  pools := h.pools
  frozen := by rw [hg]; exact h.frozen
  paged k hk := h.paged k (by unfold segOwn at hk ⊢; rwa [← hown])

variable [Host] {rt : Runtime} {S : Nat}

/-- The callees for the program's own run. -/
theorem OverE.of_seq (h : OverSpec rt S) : OverE (seqStopCfg rt) rt S := fun σ hd s pg pgt ga n gh tb m hm ↦ h σ hd s pg pgt ga n gh tb m hm.1

theorem SpreadE.of_seq (h : SpreadSpecIn AtStop rt S) : SpreadE (seqStopCfg rt) rt S :=
  fun σ hd s pg pgt ga n gh tb v m hm ↦ h σ hd s pg pgt ga n gh tb v m hm.1

theorem LinkE.of_seq (h : LinkSpec rt S) : LinkE (seqStopCfg rt) rt S := fun σ hd s pg pgt ga n gh tb m hm ↦ h σ hd s pg pgt ga n gh tb m hm.1

theorem HeapBaseE.of_seq (h : HeapBaseSpec rt S) : HeapBaseE (seqStopCfg rt) rt S := fun σ hd s pg pgt ga n gh tb m hm ↦ h σ hd s pg pgt ga n gh tb m hm.1

theorem ReadKE.of_seq (h : ReadKSpec rt S) : ReadKE (seqStopCfg rt) rt S := fun σ hd s pg pgt ga n gh tb m hm ↦ h σ hd s pg pgt ga n gh tb m hm.1

theorem GrowOneE.of_seq {sym : Label} {size align : Nat} (h : GrowOneSpecFor sym size align rt S) : GrowOneE (seqStopCfg rt) sym size align rt S :=
  fun σ hd m hm ↦ h σ hd m hm.1

end

end ProverX64V3Clmul.Execute.SegWalk
