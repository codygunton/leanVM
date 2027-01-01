module

public import ProverX64V3Clmul.Ntt.GatheredRun.SweepRows
public import ProverX64V3Clmul.Ntt.GatheredRun.SweepWalks
public import ProverX64V3Clmul.Ntt.GatheredRun.FillRun
public import ProverAsm.Runtime.RunSlot
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: a block of a sweep of the window's first block

The closure calls one of `run_layers`' three leaves for each block of a sweep: `s0` for three layers (`octL`), `s1` for
two (`quadL`), `s2` for one (`loneL`).

The premises are `OctIn N0`, `QuadIn N0` and `LoneIn N0` (`LeafIn`): the leaves' contracts (`OctPost`, `QuadPost`
and `LonePost`) within the bytes that the caller gives, with `N0` bytes of stack above the runtime's budget.

- `InS`: in the layers of the first block, at a memory `d`: the frame's words `ws`, and the group in the stage.
- `BlockCall r`: the call of the leaf of a sweep of `r` layers takes `GJob.sweepG L b` to `GJob.sweepG L (b + 1)`.
- `oct_call`, `quad_call`, `lone_call` prove it from the premises.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Ntt
open ProverX64V3Clmul.Runtime
open ProverAsm.Commit.X64.RunLayers (kAt OctArgs QuadArgs LoneArgs OctPre OctPost QuadPre QuadPost LonePre LonePost
  nttRegionsL OffStackL TablesAtL TablesApart twiddleTablesL tableAlignL)

set_option Elab.async false

@[expose] public section

/-! ## The leaves' contracts, within the caller's bytes -/

/-- The bytes that a leaf may read: the regions `rs` (the table, the captures), the read-only tables, `memcpy`'s GOT
slot, its block, the source's block, and the stack. -/
def LeafRd [Kraken.Labels] (S : Nat) (rs : List (BitVec 64 × Nat)) (blk : BitVec 64 × Nat)
    (src : Option (BitVec 64 × Nat)) (m : MachineData) (q : BitVec 64) : Prop :=
  InRegions (rs ++ tableRegions runLayersTables) q ∨ InRange (gotAddr "memcpy") 8 q ∨ InRange blk.1 blk.2 q ∨
    (∃ s ∈ src, InRange s.1 s.2 q) ∨ scratchRet m S q

/-- **A leaf's contract within the caller's bytes**, with `N0` bytes of stack above the runtime's budget. -/
def LeafIn [Host] {α : Type} (l : Label) (Pre : Nat → α → MachineData → Prop)
    (Post : Nat → α → MachineData → MachineData → Prop) (self : α → BitVec 64) (dim : α → Nat)
    (cells : α → List (BitVec 64 × Nat)) (blk : α → BitVec 64 × Nat) (src : α → Option (BitVec 64 × Nat)) (N0 : Nat) :
    Prop :=
  ∀ (a : α) (ev tb : BitVec 64) (rt : Runtime) (Rd Wr : BitVec 64 → Prop) (m : MachineData),
    Pre (rt.budget + N0) a m → NttAt m.dmem (self a) ev tb (dim a) →
    (∀ q, LeafRd (rt.budget + N0) (nttRegionsL (self a) ev tb (dim a) ++ cells a) (blk a) (src a) m q → Rd q) →
    (∀ q, InRange (blk a).1 (blk a).2 q ∨ scratchRet m (rt.budget + N0) q → Wr q) →
    Eventually (RunStepW Host.exe rt.loose Rd Wr) (fun s => s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧
      Post (rt.budget + N0) a m s.data) ⟨m, Kraken.label! l⟩

/-- `s0`'s contract: a block of three layers. -/
def OctIn [Host] (N0 : Nat) : Prop :=
  LeafIn octL OctPre OctPost (fun a => a.self) (fun a => a.N) (fun a => a.cellRegions) (fun a => (a.blk, 8 * a.be))
    (fun a => a.src.map fun s => (s.1 + BitVec.ofNat 64 (8 * a.start), 8 * a.be)) N0

/-- `s1`'s contract: a block of two layers. -/
def QuadIn [Host] (N0 : Nat) : Prop :=
  LeafIn quadL QuadPre QuadPost (fun a => a.self) (fun a => a.N) (fun a => a.cellRegions) (fun a => (a.blk, 8 * a.be))
    (fun a => a.src.map fun s => (s.1 + BitVec.ofNat 64 (8 * a.start), 8 * a.be)) N0

/-- `s2`'s contract: a block of one layer. -/
def LoneIn [Host] (N0 : Nat) : Prop :=
  LeafIn loneL LonePre LonePost (fun a => a.self) (fun a => a.N) (fun a => a.cellRegions) (fun a => (a.blk, 8 * a.be))
    (fun a => a.src.map fun s => (s.1 + BitVec.ofNat 64 (8 * a.start), 8 * a.be)) N0

/-! ## The state in the layers -/

/-- The bytes `r` are a part of the frame, off the return address and off the callee's. -/
def Slot (m0 : MachineData) (r : BitVec 64 × Nat) : Prop :=
  ∃ o, r.1 = fr m0 o ∧ 8 ≤ o ∧ 0 < r.2 ∧ o + r.2 ≤ 512

namespace LoopCx

/-- **In the layers of the window's first block**, at the machine state `m`, from the memory `e0` at 1002. -/
structure InS [Kraken.Labels] (X : LoopCx) (ws : List (Nat × BitVec 64)) (G : Nat → Nat → K) (e0 : DataMem)
    (m : MachineData) : Prop where
  r15 : reg m .r15 = X.y.pass
  df : m.df = false
  mem : X.In m.dmem
  words : Words X.m0 ws m.dmem
  kept : Kept e0 m.dmem
  same : SameOutside e0 m.dmem (X.Soft (X.grp X.line.1) stageOs)
  group : GroupAt m.dmem X.line.1 X.y.rows G

/-- The frame's words between the sweeps, before layer `L`. -/
def runW (X : LoopCx) (L : Nat) : List (Nat × BitVec 64) :=
  [(176, X.y.w), (96, BitVec.ofNat 64 X.y.gp.numNtts), (24, BitVec.ofNat 64 X.y.gp.step), (232, BitVec.ofNat 64 64),
    (448, BitVec.ofNat 64 X.y.gp.firstBlock), (144, BitVec.ofNat 64 L), (344, 0#64)]

/-- The words of a sweep of `r` layers from `L`: its blocks, a block's words, the record of the block's number, a
slab's rows. -/
def sweepW (X : LoopCx) (L r : Nat) : List (Nat × BitVec 64) :=
  [(456, BitVec.ofNat 64 (2 ^ (L - X.y.gp.layer))), (264, BitVec.ofNat 64 (2 ^ X.y.left L * 64)), (360, fr X.m0 448),
    (368, fr X.m0 456), (208, BitVec.ofNat 64 (2 ^ (X.y.left L - r)))]

/-- The captures' words. -/
def capW (X : LoopCx) : Nat → List (Nat × BitVec 64)
  | 3 => [(272, X.y.ntt), (280, fr X.m0 144), (288, fr X.m0 360), (296, fr X.m0 264), (304, X.line.1),
      (312, BitVec.ofNat 64 X.y.group), (320, fr X.m0 344), (328, fr X.m0 208), (336, fr X.m0 232)]
  | 2 => [(272, fr X.m0 360), (280, X.y.ntt), (288, fr X.m0 144), (296, fr X.m0 264), (304, X.line.1),
      (312, BitVec.ofNat 64 X.y.group), (320, fr X.m0 344), (328, fr X.m0 208), (336, fr X.m0 232)]
  | _ => [(272, X.y.ntt), (280, fr X.m0 144), (288, fr X.m0 360), (296, fr X.m0 264), (304, fr X.m0 344),
      (312, X.line.1), (320, BitVec.ofNat 64 X.y.group), (328, fr X.m0 208), (336, fr X.m0 232)]

/-- The words in the loop over a sweep's blocks. -/
def blockW' (X : LoopCx) (L r : Nat) : List (Nat × BitVec 64) := X.runW L ++ X.sweepW L r ++ X.capW r

/-- **The numbers of block `b` of a sweep** of `r` layers from `L`. -/
structure Sweep (X : LoopCx) (r L b : Nat) : Prop where
  lo : X.y.gp.layer ≤ L
  hi : L < X.y.gp.layer + X.y.gp.g
  rad : X.y.radix L = r
  blk : b < 2 ^ (L - X.y.gp.layer)
  dom : X.y.gp.firstBlock < 2 ^ X.y.gp.layer

/-- The leaf of a sweep of `r` layers. -/
def leafL : Nat → Label
  | 3 => octL
  | 2 => quadL
  | _ => loneL

/-- **The call of the leaf of a sweep of `r` layers**: one block more is done. -/
def BlockCall [Host] (r N : Nat) : Prop :=
  ∀ (X : LoopCx) (L b x t : Nat) (e0 : DataMem) (st : MachineState), X.Turn N → BlockIx X.y X.y.gp.firstBlock x t →
    X.Sweep r L b → X.InS (X.blockW' L r) (X.y.sweepG x t L b) e0 st.data → st.pc = Kraken.Labels.label! (leafL r) →
    rspOf st.data = fr X.m0 0 → reg st.data .rdi = fr X.m0 272 → reg st.data .rsi = BitVec.ofNat 64 b →
    X.Run (fun s => X.D.stop s ∨ s.pc = retOf st.data ∧ rspOf s.data = rspOf st.data + 8#64 ∧
      X.InS (X.blockW' L r) (X.y.sweepG x t L (b + 1)) e0 s.data ∧
      ∀ q, calleeSaved q = true → reg s.data q = reg st.data q) st

/-- **What a leaf's entry has**, for the block of `n` bytes at `p`. -/
structure LeafAt [Kraken.Labels] (X : LoopCx) (S : Nat) (m : MachineData) (p : BitVec 64) (n : Nat) : Prop where
  align : (rspOf m).toNat % 16 = 8
  stack : StackOk m S
  up : ∀ q, scratchRet m S q → scratchRet X.m0 X.D.S q
  low : ∀ q, scratch m S q → InRange (rspOf X.m0 - BitVec.ofNat 64 X.D.S) (X.D.S - 504) q
  ntt : ∀ r ∈ nttRegionsL X.y.ntt X.y.ev X.y.tb X.y.gp.D, OffStackL m S r.1 r.2 ∧ Apart r.1 r.2 p n
  tabs : ∀ l ∈ [".LCPI635_0", ".LCPI636_0", ".LCPI637_0"],
    TablesAtL m S (twiddleTablesL ++ [(l, ProverAsm.Commit.X64.RunLayers.layersShuffleBytes)]) ∧
      TablesApart p n (twiddleTablesL ++ [(l, ProverAsm.Commit.X64.RunLayers.layersShuffleBytes)])
  got : GotAt m S [(p, n)] ["memcpy"]
  map : Mapped m.dmem p n
  off : OffStackL m S p n
  cell : ∀ r : BitVec 64 × Nat, Slot X.m0 r → Mapped m.dmem r.1 r.2 ∧ OffStackL m S r.1 r.2 ∧ Apart r.1 r.2 p n

/-- The captures of a sweep of three layers at block `b`, as the leaf's contract reads them. -/
def octArgs (X : LoopCx) (L b : Nat) : OctArgs where
  N := X.y.gp.D
  self := X.y.ntt
  env := fr X.m0 272
  pLayer := fr X.m0 144
  pGlobal := fr X.m0 360
  pSub := fr X.m0 448
  pNb := fr X.m0 456
  pBe := fr X.m0 264
  pSrc := fr X.m0 344
  pE := fr X.m0 208
  pN := fr X.m0 232
  layer := L
  sub := X.y.gp.firstBlock
  nb := 2 ^ (L - X.y.gp.layer)
  e := 2 ^ (X.y.left L - 3)
  n := 64
  bufPtr := X.line.1
  bufLen := X.y.group
  src := none
  b := b

/-- The captures of a sweep of two layers at block `b`, as the leaf's contract reads them. -/
def quadArgs (X : LoopCx) (L b : Nat) : QuadArgs where
  N := X.y.gp.D
  self := X.y.ntt
  env := fr X.m0 272
  pLayer := fr X.m0 144
  pGlobal := fr X.m0 360
  pSub := fr X.m0 448
  pNb := fr X.m0 456
  pBe := fr X.m0 264
  pSrc := fr X.m0 344
  pQ := fr X.m0 208
  pN := fr X.m0 232
  layer := L
  sub := X.y.gp.firstBlock
  nb := 2 ^ (L - X.y.gp.layer)
  q := 2 ^ (X.y.left L - 2)
  n := 64
  bufPtr := X.line.1
  bufLen := X.y.group
  src := none
  b := b

/-- The captures of a sweep of one layer at block `b`, as the leaf's contract reads them. -/
def loneArgs (X : LoopCx) (L b : Nat) : LoneArgs where
  N := X.y.gp.D
  self := X.y.ntt
  env := fr X.m0 272
  pLayer := fr X.m0 144
  pGlobal := fr X.m0 360
  pSub := fr X.m0 448
  pNb := fr X.m0 456
  pBe := fr X.m0 264
  pSrc := fr X.m0 344
  pHalf := fr X.m0 208
  pN := fr X.m0 232
  layer := L
  sub := X.y.gp.firstBlock
  nb := 2 ^ (L - X.y.gp.layer)
  half := 2 ^ (X.y.left L - 1)
  n := 64
  bufPtr := X.line.1
  bufLen := X.y.group
  src := none
  b := b

end LoopCx

end

public section

/-! ## Words and slots -/

section
variable {m0 : MachineData} {ws : List (Nat × BitVec 64)} {d : DataMem}

/-- A word of the frame, as a leaf's contract reads it. -/
theorem cell_at (W : Words m0 ws d) (n : Nat) {o : Nat} {v : BitVec 64} (hi : ws[n]? = some (o, v)) :
    wordOf d (fr m0 o) 8 = v.toNat := (W (o, v) (List.mem_of_getElem? hi)).2

/-- A word of a record in the frame. -/
theorem cell_add (W : Words m0 ws d) (n : Nat) {o j : Nat} {v : BitVec 64} (hi : ws[n]? = some (o + j, v)) :
    wordOf d (fr m0 o + BitVec.ofNat 64 j) 8 = v.toNat := by
  rw [fr_add]
  exact cell_at W n hi

/-- A part of the frame, by its offset. -/
theorem slot_of (o k : Nat) (h : (Nat.ble 8 o && Nat.ble 1 k && Nat.ble (o + k) 512) = true) :
    Slot m0 (fr m0 o, k) := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨o, rfl, h.1.1, h.1.2, h.2⟩

end

/-- The leaves' tables are `run_layers`'. -/
theorem leaf_tables {l : Label} (hl : l ∈ [".LCPI635_0", ".LCPI636_0", ".LCPI637_0"]) :
    ∀ t ∈ twiddleTablesL ++ [(l, ProverAsm.Commit.X64.RunLayers.layersShuffleBytes)],
      t ∈ runLayersTables ∧ tableAlignL t.1 = tableAlign t.1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> decide +kernel

namespace LoopCx

section
variable [Host] {X : LoopCx} {N S : Nat} {m : MachineData} {p : BitVec 64} {n : Nat}

omit [Host] in
/-- The frame's addresses, by a sum. -/
theorem fr_sum (h0 : StackOk X.m0 S) (hS : 512 ≤ S) {o : Nat} (ho : o < 520) :
    (fr X.m0 o).toNat + 512 = (rspOf X.m0).toNat + o := by
  rw [fr_toNat h0 hS ho, Nat.add_right_comm, Nat.sub_add_cancel (Nat.le_trans hS h0.1)]

/-- **What a leaf's entry has.** -/
theorem Turn.leafAt (T : X.Turn N) (H : X.In m.dmem) (hS : S + 512 ≤ X.D.S) (hsp : rspOf m = fr X.m0 0)
    (hn : 0 < n) (hp : ∀ q, InRange p n q → X.grp X.line.1 q) (hw : NoWrap p n) : LeafAt X S m p n := by
  obtain ⟨h0, hN⟩ := T.stack H
  obtain ⟨hst, h3', hlow'⟩ := T.leaf H hS hsp
  have h3 : ∀ q, scratchRet m S q → scratchRet X.m0 X.D.S q := fun q hq => h3' q hq
  have hlines : ∀ q, InRange p n q → InWords (X.γ.tok X.c.worker) q := fun q hq =>
    lines_words H.loop.tok (H.loop.groups.1.1 q (hp q hq))
  have hoff : ∀ q, InRange p n q → ¬ scratchRet X.m0 X.D.S q := fun q hq hs =>
    H.loop.off T.site T.co (.inr (hlines q hq)) hs
  have hmc : ∀ q, InRange (gotAddr "memcpy") 8 q → X.y.R q := fun q hq => .inr ⟨"memcpy", by decide, hq⟩
  have e0 := fr0_toNat h0 hN
  have h1 := h0.1
  have h2 := h0.2.1
  have hS8 : 0 < S + 8 := Nat.succ_pos _
  refine ⟨?_, hst, h3, fun q hq => hlow' q hq, fun r hr => T.table H h3 hn hlines r hr, fun l hl => ⟨fun t ht => ?_,
    fun t ht => ?_⟩, ⟨fun l hl => ?_, List.pairwise_singleton _ _⟩, fun i hi => ?_, ⟨hw, apart_of hn hS8 fun q hq hq' =>
      hoff q hq (h3 q hq')⟩, fun r hr => ?_⟩
  · have h16 := H.loop.pre.2.2.2.2.1
    rw [hsp]
    omega
  · obtain ⟨ht1, ht2⟩ := leaf_tables hl t ht
    obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := (T.tabs H h3 hn hlines).1 t ht1
    exact ⟨b1, b3, ⟨b4, b5⟩, ht2 ▸ b2⟩
  · have ha := (T.tabs H h3 hn hlines).2 t (leaf_tables hl t ht).1
    unfold Apart at ha ⊢
    exact ha.symm
  · obtain rfl := List.mem_singleton.mp hl
    refine ⟨bytesAt_of_word H.loop.got.1, H.loop.got.2, apart_of (by decide) hS8 fun q hq hq' =>
      (T.shared H (hmc q hq)).2 (h3 q hq'), fun a ha => ?_⟩
    obtain rfl := List.mem_singleton.mp ha
    exact apart_of (by decide) hn fun q hq hq' =>
      (T.site.use (c := X.c) (.inl (hmc q hq))).2.2.1 (H.loop.rt q (hlines q hq'))
  · obtain ⟨b, hb, hin⟩ := hlines _ (ProverAsm.Runtime.inRange_ofLt hi)
    exact (H.loop.foot _ (.inr (.inr (.inr ⟨b, hb, .inl trivial, hin⟩)))).1
  · obtain ⟨a, k⟩ := r
    obtain ⟨o, ho, o1, o2, o3⟩ := hr
    simp only at ho o2 o3
    subst ho
    have hin : ∀ i < k, scratchRet X.m0 X.D.S (fr X.m0 o + BitVec.ofNat 64 i) := fun i hi => by
      rw [fr_add]
      exact fr_stk h0 hN (by omega)
    have eo := fr_sum h0 hN (o := o) (by omega)
    have eb := below_toNat (b := rspOf m) hst.1
    rw [hsp] at eb
    refine ⟨fun i hi => (H.loop.foot _ (.inr (.inl (hin i hi)))).1, ⟨?_, ?_⟩, apart_of o2 hn fun q hq hq' => ?_⟩
    · show (fr X.m0 o).toNat + k ≤ 2 ^ 64
      omega
    · have hs : (rspOf m - BitVec.ofNat 64 S).toNat + (S + 8) ≤ (fr X.m0 o).toNat := by
        rw [hsp]
        omega
      exact .inr hs
    · have h := hin (q - fr X.m0 o).toNat hq
      rw [BarFix.at_off] at h
      exact hoff q hq' h

/-- A leaf's reads are the claim's. -/
theorem LeafAt.rd (C : LeafAt X S m p n) (T : X.Turn N) (H : X.In m.dmem)
    (hp : ∀ q, InRange p n q → X.grp X.line.1 q) {cs : List (BitVec 64 × Nat)} (hcs : ∀ r ∈ cs, Slot X.m0 r) :
    ∀ q, LeafRd S (nttRegionsL X.y.ntt X.y.ev X.y.tb X.y.gp.D ++ cs) (p, n) none m q →
      jRd X.D True (fun _ => X.y.R) X.y.W X.c X.m0 X.γ q := fun q hq => by
  obtain ⟨h0, hN⟩ := T.stack H
  rcases hq with ⟨r, hr, hq⟩ | hq | hq | ⟨s, hs, -⟩ | hq
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact .inl (.inl ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), hq⟩)
      · obtain ⟨a, k⟩ := r
        obtain ⟨o, ho, -, -, o3⟩ := hcs _ hr
        simp only at ho o3 hq
        subst ho
        have hlt : (q - fr X.m0 o).toNat < k := hq
        rw [← BarFix.at_off (fr X.m0 o) q, fr_add]
        exact .inr (.inr (.inr (.inl (fr_stk h0 hN (by omega)))))
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
      exact .inl (.inl ⟨(addrOf u.1, u.2.length), List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr
        ⟨u, List.mem_append_left _ hu, rfl⟩)), hq⟩)
  · exact .inl (.inr ⟨"memcpy", by decide, hq⟩)
  · obtain ⟨b, hb, hin⟩ := lines_words H.loop.tok (H.loop.groups.1.1 q (hp q hq))
    exact .inr (.inr (.inr (.inr (.inr ⟨b, hb, .inl trivial, hin⟩))))
  · exact absurd hs (Option.not_mem_none s)
  · exact .inr (.inr (.inr (.inl (C.up q hq))))

/-- A leaf's writes are the claim's. -/
theorem LeafAt.wr (C : LeafAt X S m p n) (_T : X.Turn N) (H : X.In m.dmem)
    (hp : ∀ q, InRange p n q → X.grp X.line.1 q) :
    ∀ q, InRange p n q ∨ scratchRet m S q → jWr X.D True X.y.W X.c X.m0 X.γ q := fun q hq => by
  rcases hq with hq | hq
  · obtain ⟨b, hb, hin⟩ := lines_words H.loop.tok (H.loop.groups.1.1 q (hp q hq))
    exact .inr (.inr (.inr ⟨b, hb, .inl trivial, hin⟩))
  · exact .inr (.inl (C.up q hq))

/-! ## The numbers of a sweep -/

section
variable {r L b x t : Nat} {d d' : DataMem}

omit [Host] in
theorem Sweep.rle (F : X.Sweep r L b) : r ≤ X.y.left L := F.rad ▸ (radix_le F.hi).2.1

omit [Host] in
/-- A block is `2 ^ r` slabs. -/
theorem Sweep.slab (F : X.Sweep r L b) : 2 ^ X.y.left L = 2 ^ r * 2 ^ (X.y.left L - r) := by
  rw [← Nat.pow_add, Nat.add_sub_cancel' F.rle]

omit [Host] in
/-- A row of the block is a row of the group. -/
theorem Sweep.row (F : X.Sweep r L b) {s : Nat} (hs : s < 2 ^ X.y.left L) : b * 2 ^ X.y.left L + s < X.y.rows := by
  show _ < 2 ^ X.y.gp.g
  rw [rows_split F.lo (Nat.le_of_lt F.hi)]
  exact mul_add_lt F.blk hs

theorem Sweep.nums (F : X.Sweep r L b) (T : X.Turn N) : X.y.gp.firstBlock < 2 ^ 64 ∧ 2 ^ (L - X.y.gp.layer) < 2 ^ 64 ∧
    2 ^ X.y.left L ≤ 2 ^ 18 ∧ b < 2 ^ 64 ∧ (b + 1) * (2 ^ X.y.left L * 64) ≤ X.y.group ∧ X.y.group ≤ 2 ^ 24 := by
  have hg := T.grow.small
  have hD := T.lane.dim
  have hl := T.site.gpOk.layer_g
  have h1 := F.lo
  have h2 := F.hi
  have p1 : 2 ^ X.y.gp.layer ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have p2 : 2 ^ (L - X.y.gp.layer) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have p3 : 2 ^ X.y.left L ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) (by unfold GJob.left; omega)
  have hd := F.dom
  have hb := F.blk
  refine ⟨by omega, by omega, p3, by omega, ?_, (GJob.group_bounds hg).2.2.1⟩
  show _ ≤ 2 ^ X.y.gp.g * 64
  rw [rows_split F.lo (Nat.le_of_lt F.hi), ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)

/-- The block is in the stage. -/
theorem Sweep.block_in (F : X.Sweep r L b) (T : X.Turn N) (H : X.In d) :
    (∀ q, InRange (X.line.1 + BitVec.ofNat 64 (8 * (b * (2 ^ X.y.left L * 64)))) (8 * (2 ^ X.y.left L * 64)) q →
      X.grp X.line.1 q) ∧
      NoWrap (X.line.1 + BitVec.ofNat 64 (8 * (b * (2 ^ X.y.left L * 64)))) (8 * (2 ^ X.y.left L * 64)) := by
  obtain ⟨-, -, -, -, h5, h6⟩ := F.nums T
  have h2 := H.loop.groups.1.2
  have hgr : X.y.group = X.y.rows * 64 := rfl
  have hpos := Nat.two_pow_pos (X.y.left L)
  rw [Nat.add_mul, Nat.one_mul] at h5
  generalize b * (2 ^ X.y.left L * 64) = u at h5 ⊢
  unfold NoWrap at h2
  refine ⟨fun q hq => part_in (k := 64 * (8 * X.y.rows)) (by omega) hq, ?_⟩
  unfold NoWrap
  rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] in
/-- **A word of the block's input.** -/
theorem stage_in (F : X.Sweep r L b) (hG : GroupAt d X.line.1 X.y.rows (X.y.sweepG x t L b)) {s l : Nat}
    (hs : s < 2 ^ X.y.left L) (hl : l < 64) :
    kAt d (X.line.1 + BitVec.ofNat 64 (8 * ((b * 2 ^ X.y.left L + s) * 64 + l))) =
      X.y.stageG x t L (b * 2 ^ X.y.left L + s) l := by
  refine (kAt_of_bytes (hG.bytes (F.row hs) hl)).trans ?_
  unfold GJob.sweepG
  rw [(div_mod_of_lt hs).1]
  exact ite_eq_right (Nat.lt_irrefl b)

omit [Host] in
/-- **The group after a block.** -/
theorem sweep_group (F : X.Sweep r L b) (hw : NoWrap X.line.1 (64 * (8 * X.y.rows)))
    (hG : GroupAt d X.line.1 X.y.rows (X.y.sweepG x t L b)) (hm : Mapped d' X.line.1 (64 * (8 * X.y.rows)))
    (hs : ∀ q, X.grp X.line.1 q →
      ¬ InRange (X.line.1 + BitVec.ofNat 64 (8 * (b * (2 ^ X.y.left L * 64)))) (8 * (2 ^ X.y.left L * 64)) q →
      d'.get? q = d.get? q)
    (hin : ∀ s < 2 ^ X.y.left L, ∀ l < 64,
      kAt d' (X.line.1 + BitVec.ofNat 64 (8 * ((b * 2 ^ X.y.left L + s) * 64 + l))) =
        X.y.stageG x t (L + X.y.radix L) (b * 2 ^ X.y.left L + s) l) :
    GroupAt d' X.line.1 X.y.rows (X.y.sweepG x t L (b + 1)) := GroupAt.of_bytes fun p hp l hl => by
  have hM := Nat.two_pow_pos (X.y.left L)
  by_cases h : p / 2 ^ X.y.left L = b
  · have e : b * 2 ^ X.y.left L + p % 2 ^ X.y.left L = p := by
      rw [← h]
      exact Nat.div_add_mod' p _
    have hv := hin (p % 2 ^ X.y.left L) (Nat.mod_lt _ hM) l hl
    rw [e] at hv
    refine bytes_of_kAt (fun i hi => ?_) (hv.trans ?_)
    · show (d'.get? (X.line.1 + BitVec.ofNat 64 (8 * (p * 64 + l)) + BitVec.ofNat 64 i)).isSome
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hm _ (by omega)
    · rw [sweepG_step, ite_eq_left h]
  · have es : X.y.sweepG x t L (b + 1) p l = X.y.sweepG x t L b p l := by rw [sweepG_step, ite_eq_right h]
    rw [es]
    intro i hi
    have hi8 : i < 8 := by rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at hi
    refine Eq.trans ?_ (hG.bytes hp hl i hi)
    show d'.get? (X.line.1 + BitVec.ofNat 64 (8 * (p * 64 + l)) + BitVec.ofNat 64 i) =
      d.get? (X.line.1 + BitVec.ofNat 64 (8 * (p * 64 + l)) + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine hs _ (ProverAsm.Runtime.inRange_ofLt (by omega)) fun hq => h ?_
    -- the block's rows, by numbers
    have hrow : b * 2 ^ X.y.left L + 2 ^ X.y.left L ≤ X.y.rows := by
      have h' := F.row (s := 2 ^ X.y.left L - 1) (by omega)
      omega
    have e1 : 8 * (b * (2 ^ X.y.left L * 64)) = 512 * (b * 2 ^ X.y.left L) := by ring
    rw [e1] at hq
    unfold NoWrap at hw
    have key : b * 2 ^ X.y.left L ≤ p ∧ p < b * 2 ^ X.y.left L + 2 ^ X.y.left L := by
      generalize b * 2 ^ X.y.left L = u at hq hrow ⊢
      generalize 2 ^ X.y.left L = M at hq hrow hM ⊢
      have u1 : (X.line.1 + BitVec.ofNat 64 (512 * u)).toNat = X.line.1.toNat + 512 * u :=
        NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
      have u2 : (X.line.1 + BitVec.ofNat 64 (8 * (p * 64 + l) + i)).toNat = X.line.1.toNat + (8 * (p * 64 + l) + i) :=
        NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
      have n1 : (X.line.1 + BitVec.ofNat 64 (512 * u)).toNat + 8 * (M * 64) ≤ 2 ^ 64 := by omega
      have h' := (NativeRustcX64.Sym.inRange_iff n1).1 hq
      rw [u1, u2] at h'
      omega
    refine Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hM).mpr ?_))
      ((Nat.le_div_iff_mul_le hM).mpr key.1)
    rw [Nat.succ_mul]
    exact key.2

end

omit [Host] in
/-- The words in the loop over a sweep's blocks are words of the frame. -/
theorem blockW_off (X : LoopCx) (L r : Nat) : ((X.blockW' L r).map Prod.fst).all (offOk []) = true := by
  match r with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

/-- **After a leaf's return**: the state in the layers, with one block more. -/
theorem LeafAt.finish {r L b x t : Nat} {e0 : DataMem} {m' : MachineData} {Be : Nat}
    (C : LeafAt X S m p (8 * Be)) (T : X.Turn N) (hp : ∀ q, InRange p (8 * Be) q → X.grp X.line.1 q)
    (F : X.Sweep r L b) (Q : X.InS (X.blockW' L r) (X.y.sweepG x t L b) e0 m)
    (hbe : Be = 2 ^ X.y.left L * 64)
    (hblk : p = X.line.1 + BitVec.ofNat 64 (8 * (b * (2 ^ X.y.left L * 64))))
    (hsame : SameOutside m.dmem m'.dmem (fun q => InRange p (8 * Be) q ∨ scratch m S q)) (hsv : Saved m m')
    (hdf : m'.df = false)
    (hin : ∀ s < 2 ^ X.y.left L, ∀ l < 64,
      kAt m'.dmem (X.line.1 + BitVec.ofNat 64 (8 * ((b * 2 ^ X.y.left L + s) * 64 + l))) =
        X.y.stageG x t (L + X.y.radix L) (b * 2 ^ X.y.left L + s) l) :
    X.InS (X.blockW' L r) (X.y.sweepG x t L (b + 1)) e0 m' ∧
      ∀ q, calleeSaved q = true → reg m' q = reg m q := by
  have H := Q.mem
  have hU : ∀ q, X.grp X.line.1 q → X.y.W X.c q ∨ InWords (X.γ.tok X.c.worker) q := fun q hq => T.stage H hq
  have hs : SameOutside m.dmem m'.dmem (X.Soft (X.grp X.line.1) []) := hsame.mono fun q hq =>
    hq.elim (fun hq => .inl (hp q hq)) fun hq => .inr (.inl (C.low q hq))
  have H' : X.In m'.dmem := H.soft T.site T.grow T.co hU rfl hsv.2 hs
  refine ⟨⟨(hsv.1 .r15 rfl).trans Q.r15, hdf, H', T.words H rfl hs hU (blockW_off X L r) Q.words,
    fun q hq => hsv.2 q (Q.kept q hq),
    fun q hq => (hs q fun h => hq ?_).trans (Q.same q hq), sweep_group F H.loop.groups.1.2 Q.group (fun i hi => ?_)
      (fun q hq hq' => hsame q fun h => ?_) hin⟩, hsv.1⟩
  · rcases h with h | h | ⟨o, ho, -⟩
    · exact .inl h
    · exact .inr (.inl h)
    · cases ho
  · obtain ⟨b', hb', hin'⟩ := lines_words H'.loop.tok (H'.loop.groups.1.1 _ (ProverAsm.Runtime.inRange_ofLt hi))
    exact (H'.loop.foot _ (.inr (.inr (.inr ⟨b', hb', .inl trivial, hin'⟩)))).1
  · subst hbe hblk
    rcases h with h | h
    · exact hq' h
    · exact H.loop.off T.site T.co (hU q hq) (C.up q (BarFix.toRet h))

/-! ## The three leaves -/

/-- **A block of a sweep of three layers**, from its leaf's contract. -/
theorem oct_call {N0 : Nat} (hL : OctIn N0) (hN : N0 + 512 ≤ N) : BlockCall 3 N := by
  intro X L b x t e0 st T hx F Q hpc hsp hdi hsi
  have hok := T.site.gpOk
  have hroom := T.room
  have H := Q.mem
  have W := Q.words
  obtain ⟨S, eS⟩ : ∃ S, S = X.D.rt.budget + N0 := ⟨_, rfl⟩
  have hS : S + 512 ≤ X.D.S := by omega
  obtain ⟨n1, n2, n3, n4, n5⟩ := F.nums T
  have hl := hok.layer_g
  have hlt : L + 2 < X.y.gp.D := by
    have := F.rle
    unfold GJob.left at this
    omega
  let a := octArgs X L b
  have h2e : 2 ^ X.y.left L = 8 * 2 ^ (X.y.left L - 3) := F.slab
  have hbe : a.be = 2 ^ X.y.left L * 64 := by
    show 8 * 2 ^ (X.y.left L - 3) * 64 = _
    rw [h2e]
  have hblk : a.blk = X.line.1 + BitVec.ofNat 64 (8 * (b * (2 ^ X.y.left L * 64))) := by
    show X.line.1 + BitVec.ofNat 64 (8 * (b * a.be)) = _
    rw [hbe]
  have hreg := F.block_in T H
  have hpos : 0 < 8 * (2 ^ X.y.left L * 64) := by
    have := Nat.two_pow_pos (X.y.left L)
    omega
  have C : LeafAt X S st.data a.blk (8 * a.be) := by
    rw [hblk, hbe]
    exact T.leafAt H hS hsp hpos hreg.1 hreg.2
  have hcells : ∀ c ∈ a.cells, wordOf st.data.dmem c.1 8 = c.2.toNat :=
    List.forall_mem_cons.mpr ⟨cell_at W 12 (o := 272) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 13 (o := 272) (j := 8) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 14 (o := 272) (j := 16) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 15 (o := 272) (j := 24) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 16 (o := 272) (j := 32) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 17 (o := 272) (j := 40) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 18 (o := 272) (j := 48) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 19 (o := 272) (j := 56) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 20 (o := 272) (j := 64) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 5 (o := 144) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 9 (o := 360) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 10 (o := 360) (j := 8) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 4 (o := 448) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 7 (o := 456) rfl,
    List.forall_mem_cons.mpr ⟨(cell_at W 8 (o := 264) rfl).trans
      (congrArg (fun n => (BitVec.ofNat 64 n).toNat) hbe.symm),
    List.forall_mem_cons.mpr ⟨cell_at W 6 (o := 344) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 11 (o := 208) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 3 (o := 232) rfl,
    fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hregs : ∀ r ∈ a.cellRegions, Slot X.m0 r :=
    List.forall_mem_cons.mpr ⟨slot_of 272 72 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 144 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 360 16 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 448 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 456 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 264 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 344 16 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 208 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 232 8 rfl,
    fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hP : OctPre S a st.data := by
    refine ⟨Q.df, C.align, C.stack, hdi, ?_, hcells, fun r hr => C.cell r (hregs r hr), ⟨X.y.ev, X.y.tb,
      H.loop.inv.2.1, C.ntt⟩, (C.tabs ".LCPI635_0" (by simp)).1, (C.tabs ".LCPI635_0" (by simp)).2, C.got,
      T.lane.dim, hlt, dom_lt F.lo F.dom F.blk, ?_, ?_, ?_, (by decide : 64 < 2 ^ 64),
      Nat.mul_pos (Nat.two_pow_pos _) (show 0 < 64 by decide), ?_, ?_, C.map, C.off, trivial⟩
    · show (reg st.data .rsi).toNat = b
      rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt n4]
    · exact n1
    · exact n2
    · show 2 ^ (X.y.left L - 3) < 2 ^ 64
      omega
    · show (b + 1) * a.be ≤ X.y.group
      rw [hbe]
      exact n5.1
    · show 8 * X.y.group < 2 ^ 64
      omega
  have hw : ∀ q, InRange a.blk (8 * a.be) q → X.grp X.line.1 q := fun q hq => by
    rw [hblk, hbe] at hq
    exact hreg.1 q hq
  subst eS
  have R := runW_in (hL a X.y.ev X.y.tb X.D.rt (jRd X.D True (fun _ => X.y.R) X.y.W X.c X.m0 X.γ)
    (jWr X.D True X.y.W X.c X.m0 X.γ) st.data hP H.loop.inv.2.1 (C.rd T H hw hregs) (C.wr T H hw))
  have es : (⟨st.data, Kraken.label! octL⟩ : MachineState) = st := by
    show _ = (⟨st.data, st.pc⟩ : MachineState)
    rw [hpc]
    rfl
  rw [es] at R
  refine Eventually.monoR R fun s hs => ?_
  obtain ⟨p1, p2, P⟩ := hs
  · refine .inr ⟨p1, p2, ?_⟩
    -- the rows
    refine C.finish T hw F Q hbe hblk P.2.1 P.2.2.1 P.2.2.2 fun s' hs' l hl => ?_
    obtain ⟨k', r', hk', hr', rfl⟩ : ∃ k' r', k' < 8 ∧ r' < 2 ^ (X.y.left L - 3) ∧
        s' = k' * 2 ^ (X.y.left L - 3) + r' :=
      ⟨s' / 2 ^ (X.y.left L - 3), s' % 2 ^ (X.y.left L - 3), (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
        (by rw [← h2e]; exact hs'), Nat.mod_lt _ (Nat.two_pow_pos _), (Nat.div_add_mod' _ _).symm⟩
    have hp := P.1 r' hr' l hl k' hk'
    have b1 : a.blk + BitVec.ofNat 64 (8 * ((k' * 2 ^ (X.y.left L - 3) + r') * 64 + l)) =
        X.line.1 + BitVec.ofNat 64 (8 * ((b * 2 ^ X.y.left L + (k' * 2 ^ (X.y.left L - 3) + r')) * 64 + l)) := by
      rw [hblk, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      ring
    rw [← b1, oct_rows (x := x) (t := t) hok T.lane.dim F.lo F.hi F.dom F.blk F.rad (l := l) hk' hr']
    refine hp.trans ?_
    have e : ((List.range 8).map fun i => kAt st.data.dmem (a.inPtr + BitVec.ofNat 64
        (8 * (a.start + (i * 2 ^ (X.y.left L - 3) + r') * 64 + l)))) = (List.range 8).map fun i =>
          X.y.stageG x t L (b * 2 ^ X.y.left L + (i * 2 ^ (X.y.left L - 3) + r')) l :=
      List.map_congr_left fun i hi => by
        have hi' := List.mem_range.mp hi
        have hlt : i * 2 ^ (X.y.left L - 3) + r' < 2 ^ X.y.left L := by
          rw [h2e]
          exact mul_add_lt hi' hr'
        refine Eq.trans ?_ (stage_in F Q.group hlt hl)
        have a1 : 8 * (a.start + (i * 2 ^ (X.y.left L - 3) + r') * 64 + l) =
            8 * ((b * 2 ^ X.y.left L + (i * 2 ^ (X.y.left L - 3) + r')) * 64 + l) := by
          show 8 * (b * a.be + (i * 2 ^ (X.y.left L - 3) + r') * 64 + l) = _
          rw [hbe]
          ring
        rw [a1]
        rfl
    exact congrArg (fun xs => (ProverAsm.Model.Ntt.runSchedule radix8Schedule a.tws xs).getD k' 0) e

/-- **A block of a sweep of two layers**, from its leaf's contract. -/
theorem quad_call {N0 : Nat} (hL : QuadIn N0) (hN : N0 + 512 ≤ N) : BlockCall 2 N := by
  intro X L b x t e0 st T hx F Q hpc hsp hdi hsi
  have hok := T.site.gpOk
  have hroom := T.room
  have H := Q.mem
  have W := Q.words
  obtain ⟨S, eS⟩ : ∃ S, S = X.D.rt.budget + N0 := ⟨_, rfl⟩
  have hS : S + 512 ≤ X.D.S := by omega
  obtain ⟨n1, n2, n3, n4, n5⟩ := F.nums T
  have hl := hok.layer_g
  have hlt : L + 1 < X.y.gp.D := by
    have := F.rle
    unfold GJob.left at this
    omega
  let a := quadArgs X L b
  have h2e : 2 ^ X.y.left L = 4 * 2 ^ (X.y.left L - 2) := F.slab
  have hbe : a.be = 2 ^ X.y.left L * 64 := by
    show 4 * 2 ^ (X.y.left L - 2) * 64 = _
    rw [h2e]
  have hblk : a.blk = X.line.1 + BitVec.ofNat 64 (8 * (b * (2 ^ X.y.left L * 64))) := by
    show X.line.1 + BitVec.ofNat 64 (8 * (b * a.be)) = _
    rw [hbe]
  have hreg := F.block_in T H
  have hpos : 0 < 8 * (2 ^ X.y.left L * 64) := by
    have := Nat.two_pow_pos (X.y.left L)
    omega
  have C : LeafAt X S st.data a.blk (8 * a.be) := by
    rw [hblk, hbe]
    exact T.leafAt H hS hsp hpos hreg.1 hreg.2
  have hcells : ∀ c ∈ a.cells, wordOf st.data.dmem c.1 8 = c.2.toNat :=
    List.forall_mem_cons.mpr ⟨cell_at W 12 (o := 272) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 13 (o := 272) (j := 8) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 14 (o := 272) (j := 16) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 15 (o := 272) (j := 24) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 16 (o := 272) (j := 32) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 17 (o := 272) (j := 40) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 18 (o := 272) (j := 48) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 19 (o := 272) (j := 56) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 20 (o := 272) (j := 64) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 9 (o := 360) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 10 (o := 360) (j := 8) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 4 (o := 448) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 7 (o := 456) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 5 (o := 144) rfl,
    List.forall_mem_cons.mpr ⟨(cell_at W 8 (o := 264) rfl).trans
      (congrArg (fun n => (BitVec.ofNat 64 n).toNat) hbe.symm),
    List.forall_mem_cons.mpr ⟨cell_at W 6 (o := 344) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 11 (o := 208) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 3 (o := 232) rfl,
    fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hregs : ∀ r ∈ a.cellRegions, Slot X.m0 r :=
    List.forall_mem_cons.mpr ⟨slot_of 272 72 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 360 16 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 448 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 456 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 144 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 264 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 344 16 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 208 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 232 8 rfl,
    fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hP : QuadPre S a st.data := by
    refine ⟨Q.df, C.align, C.stack, hdi, ?_, hcells, fun r hr => C.cell r (hregs r hr), ⟨X.y.ev, X.y.tb,
      H.loop.inv.2.1, C.ntt⟩, (C.tabs ".LCPI636_0" (by simp)).1, (C.tabs ".LCPI636_0" (by simp)).2, C.got,
      T.lane.dim, hlt, dom_lt F.lo F.dom F.blk, ?_, ?_, ?_, (by decide : 64 < 2 ^ 64),
      Nat.mul_pos (Nat.two_pow_pos _) (show 0 < 64 by decide), ?_, ?_, C.map, C.off, trivial⟩
    · show (reg st.data .rsi).toNat = b
      rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt n4]
    · exact n1
    · exact n2
    · show 2 ^ (X.y.left L - 2) < 2 ^ 64
      omega
    · show (b + 1) * a.be ≤ X.y.group
      rw [hbe]
      exact n5.1
    · show 8 * X.y.group < 2 ^ 64
      omega
  have hw : ∀ q, InRange a.blk (8 * a.be) q → X.grp X.line.1 q := fun q hq => by
    rw [hblk, hbe] at hq
    exact hreg.1 q hq
  subst eS
  have R := runW_in (hL a X.y.ev X.y.tb X.D.rt (jRd X.D True (fun _ => X.y.R) X.y.W X.c X.m0 X.γ)
    (jWr X.D True X.y.W X.c X.m0 X.γ) st.data hP H.loop.inv.2.1 (C.rd T H hw hregs) (C.wr T H hw))
  have es : (⟨st.data, Kraken.label! quadL⟩ : MachineState) = st := by
    show _ = (⟨st.data, st.pc⟩ : MachineState)
    rw [hpc]
    rfl
  rw [es] at R
  refine Eventually.monoR R fun s hs => ?_
  obtain ⟨p1, p2, P⟩ := hs
  · refine .inr ⟨p1, p2, ?_⟩
    -- the rows
    refine C.finish T hw F Q hbe hblk P.2.1 P.2.2.1 P.2.2.2 fun s' hs' l hl => ?_
    obtain ⟨k', r', hk', hr', rfl⟩ : ∃ k' r', k' < 4 ∧ r' < 2 ^ (X.y.left L - 2) ∧
        s' = k' * 2 ^ (X.y.left L - 2) + r' :=
      ⟨s' / 2 ^ (X.y.left L - 2), s' % 2 ^ (X.y.left L - 2), (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
        (by rw [← h2e]; exact hs'), Nat.mod_lt _ (Nat.two_pow_pos _), (Nat.div_add_mod' _ _).symm⟩
    have hp := P.1 r' hr' l hl k' hk'
    have b1 : a.blk + BitVec.ofNat 64 (8 * ((k' * 2 ^ (X.y.left L - 2) + r') * 64 + l)) =
        X.line.1 + BitVec.ofNat 64 (8 * ((b * 2 ^ X.y.left L + (k' * 2 ^ (X.y.left L - 2) + r')) * 64 + l)) := by
      rw [hblk, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      ring
    rw [← b1, quad_rows (x := x) (t := t) hok T.lane.dim F.lo F.hi F.dom F.blk F.rad (l := l) hk' hr']
    refine hp.trans ?_
    have e : ((List.range 4).map fun i => kAt st.data.dmem (a.inPtr + BitVec.ofNat 64
        (8 * (a.start + (i * 2 ^ (X.y.left L - 2) + r') * 64 + l)))) = (List.range 4).map fun i =>
          X.y.stageG x t L (b * 2 ^ X.y.left L + (i * 2 ^ (X.y.left L - 2) + r')) l :=
      List.map_congr_left fun i hi => by
        have hi' := List.mem_range.mp hi
        have hlt : i * 2 ^ (X.y.left L - 2) + r' < 2 ^ X.y.left L := by
          rw [h2e]
          exact mul_add_lt hi' hr'
        refine Eq.trans ?_ (stage_in F Q.group hlt hl)
        have a1 : 8 * (a.start + (i * 2 ^ (X.y.left L - 2) + r') * 64 + l) =
            8 * ((b * 2 ^ X.y.left L + (i * 2 ^ (X.y.left L - 2) + r')) * 64 + l) := by
          show 8 * (b * a.be + (i * 2 ^ (X.y.left L - 2) + r') * 64 + l) = _
          rw [hbe]
          ring
        rw [a1]
        rfl
    exact congrArg (fun xs => (ProverAsm.Model.Ntt.runSchedule radix4Schedule a.tws xs).getD k' 0) e

/-- **A block of a sweep of one layer**, from its leaf's contract. -/
theorem lone_call {N0 : Nat} (hL : LoneIn N0) (hN : N0 + 512 ≤ N) : BlockCall 1 N := by
  intro X L b x t e0 st T hx F Q hpc hsp hdi hsi
  have hok := T.site.gpOk
  have hroom := T.room
  have H := Q.mem
  have W := Q.words
  obtain ⟨S, eS⟩ : ∃ S, S = X.D.rt.budget + N0 := ⟨_, rfl⟩
  have hS : S + 512 ≤ X.D.S := by omega
  obtain ⟨n1, n2, n3, n4, n5⟩ := F.nums T
  have hl := hok.layer_g
  have hlt : L < X.y.gp.D := by
    have := F.rle
    unfold GJob.left at this
    omega
  let a := loneArgs X L b
  have h2e : 2 ^ X.y.left L = 2 * 2 ^ (X.y.left L - 1) := F.slab
  have hbe : a.be = 2 ^ X.y.left L * 64 := by
    show 2 * 2 ^ (X.y.left L - 1) * 64 = _
    rw [h2e]
  have hblk : a.blk = X.line.1 + BitVec.ofNat 64 (8 * (b * (2 ^ X.y.left L * 64))) := by
    show X.line.1 + BitVec.ofNat 64 (8 * (b * a.be)) = _
    rw [hbe]
  have hreg := F.block_in T H
  have hpos : 0 < 8 * (2 ^ X.y.left L * 64) := by
    have := Nat.two_pow_pos (X.y.left L)
    omega
  have C : LeafAt X S st.data a.blk (8 * a.be) := by
    rw [hblk, hbe]
    exact T.leafAt H hS hsp hpos hreg.1 hreg.2
  have hcells : ∀ c ∈ a.cells, wordOf st.data.dmem c.1 8 = c.2.toNat :=
    List.forall_mem_cons.mpr ⟨cell_at W 12 (o := 272) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 13 (o := 272) (j := 8) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 14 (o := 272) (j := 16) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 15 (o := 272) (j := 24) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 16 (o := 272) (j := 32) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 17 (o := 272) (j := 40) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 18 (o := 272) (j := 48) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 19 (o := 272) (j := 56) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 20 (o := 272) (j := 64) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 5 (o := 144) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 9 (o := 360) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 10 (o := 360) (j := 8) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 4 (o := 448) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 7 (o := 456) rfl,
    List.forall_mem_cons.mpr ⟨(cell_at W 8 (o := 264) rfl).trans
      (congrArg (fun n => (BitVec.ofNat 64 n).toNat) hbe.symm),
    List.forall_mem_cons.mpr ⟨cell_at W 6 (o := 344) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 11 (o := 208) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 3 (o := 232) rfl,
    fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hregs : ∀ r ∈ a.cellRegions, Slot X.m0 r :=
    List.forall_mem_cons.mpr ⟨slot_of 272 72 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 144 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 360 16 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 448 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 456 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 264 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 344 16 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 208 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 232 8 rfl,
    fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hP : LonePre S a st.data := by
    refine ⟨Q.df, C.align, C.stack, hdi, ?_, hcells, fun r hr => C.cell r (hregs r hr), ⟨X.y.ev, X.y.tb,
      H.loop.inv.2.1, C.ntt⟩, (C.tabs ".LCPI637_0" (by simp)).1, (C.tabs ".LCPI637_0" (by simp)).2, C.got,
      T.lane.dim, hlt, dom_lt F.lo F.dom F.blk, ?_, ?_, ?_, (by decide : 64 < 2 ^ 64), ?_, ?_, C.map, C.off, trivial⟩
    · show (reg st.data .rsi).toNat = b
      rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt n4]
    · exact n1
    · exact n2
    · show 2 ^ (X.y.left L - 1) < 2 ^ 64
      omega
    · show (b + 1) * a.be ≤ X.y.group
      rw [hbe]
      exact n5.1
    · show 8 * X.y.group < 2 ^ 64
      omega
  have hw : ∀ q, InRange a.blk (8 * a.be) q → X.grp X.line.1 q := fun q hq => by
    rw [hblk, hbe] at hq
    exact hreg.1 q hq
  subst eS
  have R := runW_in (hL a X.y.ev X.y.tb X.D.rt (jRd X.D True (fun _ => X.y.R) X.y.W X.c X.m0 X.γ)
    (jWr X.D True X.y.W X.c X.m0 X.γ) st.data hP H.loop.inv.2.1 (C.rd T H hw hregs) (C.wr T H hw))
  have es : (⟨st.data, Kraken.label! loneL⟩ : MachineState) = st := by
    show _ = (⟨st.data, st.pc⟩ : MachineState)
    rw [hpc]
    rfl
  rw [es] at R
  refine Eventually.monoR R fun s hs => ?_
  obtain ⟨p1, p2, P⟩ := hs
  · refine .inr ⟨p1, p2, ?_⟩
    -- the rows
    have hlo : ∀ r < 2 ^ (X.y.left L - 1), ∀ l < 64,
        kAt s.data.dmem (X.line.1 + BitVec.ofNat 64 (8 * ((b * 2 ^ X.y.left L + r) * 64 + l))) =
            X.y.stageG x t (L + X.y.radix L) (b * 2 ^ X.y.left L + r) l ∧
          kAt s.data.dmem (X.line.1 +
              BitVec.ofNat 64 (8 * ((b * 2 ^ X.y.left L + (2 ^ (X.y.left L - 1) + r)) * 64 + l))) =
            X.y.stageG x t (L + X.y.radix L) (b * 2 ^ X.y.left L + (2 ^ (X.y.left L - 1) + r)) l := fun r hr' l hl => by
      have hp := P.1 r hr' l hl
      have i1 := stage_in F Q.group (s := r) (by omega) hl
      have i2 := stage_in F Q.group (s := 2 ^ (X.y.left L - 1) + r) (by omega) hl
      have a1 : 8 * (a.start + r * 64 + l) = 8 * ((b * 2 ^ X.y.left L + r) * 64 + l) := by
        show 8 * (b * a.be + r * 64 + l) = _
        rw [hbe]
        ring
      have a2 : 8 * (a.start + (2 ^ (X.y.left L - 1) + r) * 64 + l) =
          8 * ((b * 2 ^ X.y.left L + (2 ^ (X.y.left L - 1) + r)) * 64 + l) := by
        show 8 * (b * a.be + (2 ^ (X.y.left L - 1) + r) * 64 + l) = _
        rw [hbe]
        ring
      have b1 : a.blk + BitVec.ofNat 64 (8 * (r * 64 + l)) =
          X.line.1 + BitVec.ofNat 64 (8 * ((b * 2 ^ X.y.left L + r) * 64 + l)) := by
        rw [hblk, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        ring
      have b2 : a.blk + BitVec.ofNat 64 (8 * ((2 ^ (X.y.left L - 1) + r) * 64 + l)) =
          X.line.1 + BitVec.ofNat 64 (8 * ((b * 2 ^ X.y.left L + (2 ^ (X.y.left L - 1) + r)) * 64 + l)) := by
        rw [hblk, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        ring
      have o := lone_rows (x := x) (t := t) hok T.lane.dim F.lo F.hi F.dom F.blk F.rad (l := l) hr'
      rw [← a1] at i1
      rw [← a2] at i2
      rw [← i1, ← i2] at o
      rw [← b1, ← b2]
      exact ⟨hp.1.trans o.1.symm, hp.2.trans o.2.symm⟩
    refine C.finish T hw F Q hbe hblk P.2.1 P.2.2.1 P.2.2.2 fun s' hs' l hl => ?_
    by_cases h : s' < 2 ^ (X.y.left L - 1)
    · exact (hlo s' h l hl).1
    · have h' := (hlo (s' - 2 ^ (X.y.left L - 1)) (by omega) l hl).2
      rwa [Nat.add_sub_cancel' (Nat.le_of_not_lt h)] at h'

end

end LoopCx

end

#guard_axioms LoopCx.oct_call
#guard_axioms LoopCx.quad_call
#guard_axioms LoopCx.lone_call

end ProverX64V3Clmul.Ntt.GatheredRun
