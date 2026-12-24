module

public import ProverAsm.Bus.X64.Products.E.Facts
public import ProverAsm.Bus.X64.Products.R.Cuts
public import ProverAsm.Transcript.X64Tier.Common
public import ProverAsm.Bus.X64.Products.Step

/-!
# `gkr::prove_products_with`: what `R`'s cuts carry

- `Rest`: what remains of `productsA`'s run on the transcript, from a sponge, after the bytes sent
  so far; `Rest.start` at the entry, `Rest.send` and `Rest.sample` across a step of the script.
  `productsA` is the two roots' sends (`root`), then `afterRoots` (`productsA_eq`).
- `PsAt`: the `ProverState` at the entry's RDX holding that run: the sponge, the entry's proof and
  the bytes, the entry's openings, the proof's block the entry's or one handed out during the call
  (`Handed`, as `PsPost` has it at the return).
- `PR`: what every cut from `rt` (`.LBB384_148`, directive 1207) on carries: `Base`, `D`, `IN_TASK`'s
  address (ghost 41), at the runtime's `σ` the live blocks the call may not take kept, the pool ready (`PoolNow`),
  the three clones of the `ones`, the transcript (`PsAt`, `Rest`) and the three trees' layers
  (`LayersAt`, ghosts `120 + 3 t` on); `PRt`, `rt`'s, with the transcript as at the entry.
- `RootsAt`, `LaneVals`, `LanesAt`: the roots in memory (at `R.hd2`), their lanes as ghosts (at `R.cp`),
  and past the assertion `roots[0] = roots[1]` (from `R.cp`'s leaves on).
- `PR.frame`: `PR` across writes to the stack and to arguments' bytes in no block the call may free,
  its ghosts kept, the run and the `ProverState` after them given: every other byte it reads is memory
  a call may change at the entry (`regions_not_rtMem`), a `Leaves`' block's, a GOT slot's or one
  `PoolReady` reads (`PoolFoot.not_regions`); `PR.frameP`, also across writes to the proof's block
  (`ProofBlk`), apart from the call's (`CallBlk`); `PR.stack`, across writes to the stack.
-/

namespace ProverAsm.Bus.X64.Products.R

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile

@[expose] public section

/-! ## The transcript's run -/

/-- **What remains of `productsA`'s run**: the script `k` from the sponge `sp`, the bytes `bytes`
sent before it. -/
def Rest (a : ProductsArgs) (k : Script (List E × List E)) (sp : Sponge) (bytes : List UInt8) :
    Prop :=
  transcriptRun (productsA a.D a.P) a.ps.sponge =
    (transcriptRun k sp).map fun q => (q.1, q.2.1, bytes ++ q.2.2)

theorem Rest.start (a : ProductsArgs) : Rest a (productsA a.D a.P) a.ps.sponge [] := by
  unfold Rest
  cases transcriptRun (productsA a.D a.P) a.ps.sponge <;> rfl

theorem Rest.send {a : ProductsArgs} {x : E} {k : Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} (h : Rest a (.send x k) sp bytes) :
    Rest a k (ProverAsm.Statement.Transcript.observed sp x) (bytes ++ x.toBytes) := by
  unfold Rest at h ⊢
  rw [h]
  show ((transcriptRun k (ProverAsm.Statement.Transcript.observed sp x)).map _).map _ = _
  cases transcriptRun k (ProverAsm.Statement.Transcript.observed sp x) <;> simp

theorem Rest.sample {a : ProductsArgs} {k : E → Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} (h : Rest a (.sample k) sp bytes) :
    Rest a (k (ProverAsm.Statement.Transcript.sampled sp).1) (ProverAsm.Statement.Transcript.sampled sp).2 bytes := h

/-- Tree `t`'s root: the first entry of its top layer. -/
def root (a : ProductsArgs) (t : Fin 3) : E := ((treeLayers a.D (a.P t)).getD a.D #[]).getD 0 0

/-- `productsA` after the two roots: the layers' walk from the roots. -/
def afterRoots (a : ProductsArgs) : Script (List E × List E) :=
  ((gkrLayersA (treeLayers a.D (a.P 0)) (treeLayers a.D (a.P 1)) (treeLayers a.D (a.P 2)) a.D
      ⟨[root a 0, root a 0, root a 2], []⟩).bind fun s => .ret (root a 2, s.point, s.values)).bind
    fun g => .ret g.2

/-- `productsA`: the roots of trees 0 and 2 sent, then `afterRoots`. -/
theorem productsA_eq (a : ProductsArgs) :
    productsA a.D a.P = .send (root a 0) (.send (root a 2) (afterRoots a)) := rfl

/-! ## The `ProverState` -/

/-- **The `ProverState`** at `ps` holding the run so far: the sponge `sp`, the entry's proof and then
`bytes`, the entry's openings; its proof's block the entry's or one handed out during the call
from the runtime's memory, unmapped memory or what the call may free. -/
def PsAt [Kraken.Labels] (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat) (sc : Scratches)
    (a : ProductsArgs) (σ : RtState) (ps : BitVec 64) (sp : Sponge) (bytes : List UInt8)
    (d : MachineData) : Prop :=
  ∃ pv, TranscriptTier.ProverStateAt σ d.dmem ps sp (a.ps.proof ++ bytes) a.ps.openings
      { a.ps.heap with proof := pv } ∧
    (pv.block 1 = a.ps.proofBlock ∨ ∀ b ∈ pv.block 1, Handed S σ0 σ (a.freed T sc) m0 d b.1 b.2) ∧
    TranscriptTier.RcAt d.dmem

/-! ## The facts -/

/-- **A block of the call's** at a cut from `rt` on: a tree's layers' `Vec`'s block (ghosts
`120 + 3 t`, `121 + 3 t`), a layer's buffer (the words at `off p (24 j)`, `j` below the length,
ghost `122 + 3 t`), a clone's block (ghost `E.blkG t`), or a worker's current scratch lines (the
capacity and pointer its `SCRATCH` cell holds, at `8` and `16`). -/
def CallBlk (T : Nat) (sc : Scratches) (a : ProductsArgs) (g : Nat → BitVec 64) (d : MachineData)
    (b : BitVec 64 × Nat) : Prop :=
  (∃ t : Fin 3, b = (g (121 + 3 * t.val), 24 * (g (120 + 3 * t.val)).toNat) ∨
    (∃ j < (g (122 + 3 * t.val)).toNat, ∃ cap q, UsizeAt d.dmem (off (g (121 + 3 * t.val)) (24 * j)) cap ∧
      UsizeAt d.dmem (off (off (g (121 + 3 * t.val)) (24 * j)) 8) q.toNat ∧ b = (q, 24 * cap)) ∨
    ((a.leaves t).ones ≠ [] ∧ b = (g (E.blkG t), 16 * (a.leaves t).ones.length))) ∨
  ∃ i < T, ∃ cap q, WordAt d.dmem (scratchCell (sc.tbs i) sc.off + 8#64) 8 cap ∧
    WordAt d.dmem (scratchCell (sc.tbs i) sc.off + 16#64) 8 q.toNat ∧ 0 < cap ∧ b = lineBlock (q, cap)

/-- Where a block of the call's comes from: tree `t`'s layers' `Vec`, its layer `j`, its clone, worker
`i`'s current lines. -/
inductive BlkKey where
  | vec (t : Fin 3)
  | lvl (t : Fin 3) (j : Nat)
  | clone (t : Fin 3)
  | line (i : Nat)
  deriving DecidableEq

/-- **The block of the call's from `k`** (`CallBlk`, keyed). -/
def KeyBlk (T : Nat) (sc : Scratches) (a : ProductsArgs) (g : Nat → BitVec 64) (d : MachineData) :
    BlkKey → BitVec 64 × Nat → Prop
  | .vec t, b => b = (g (121 + 3 * t.val), 24 * (g (120 + 3 * t.val)).toNat)
  | .lvl t j, b => j < (g (122 + 3 * t.val)).toNat ∧ ∃ cap q, UsizeAt d.dmem (off (g (121 + 3 * t.val)) (24 * j)) cap ∧
      UsizeAt d.dmem (off (off (g (121 + 3 * t.val)) (24 * j)) 8) q.toNat ∧ b = (q, 24 * cap)
  | .clone t, b => (a.leaves t).ones ≠ [] ∧ b = (g (E.blkG t), 16 * (a.leaves t).ones.length)
  | .line i, b => i < T ∧ ∃ cap q, WordAt d.dmem (scratchCell (sc.tbs i) sc.off + 8#64) 8 cap ∧
      WordAt d.dmem (scratchCell (sc.tbs i) sc.off + 16#64) 8 q.toNat ∧ 0 < cap ∧ b = lineBlock (q, cap)

/-- A block of the call's is the block from some key. -/
theorem callBlk_iff {T : Nat} {sc : Scratches} {a : ProductsArgs} {g : Nat → BitVec 64} {d : MachineData}
    {b : BitVec 64 × Nat} : CallBlk T sc a g d b ↔ ∃ k, KeyBlk T sc a g d k b := by
  constructor
  · rintro (⟨t, h | ⟨j, hj, h⟩ | h⟩ | ⟨i, hi, h⟩)
    exacts [⟨.vec t, h⟩, ⟨.lvl t j, hj, h⟩, ⟨.clone t, h⟩, ⟨.line i, hi, h⟩]
  · rintro ⟨k, h⟩
    match k, h with
    | .vec t, h => exact .inl ⟨t, .inl h⟩
    | .lvl t j, ⟨hj, h⟩ => exact .inl ⟨t, .inr (.inl ⟨j, hj, h⟩)⟩
    | .clone t, h => exact .inl ⟨t, .inr (.inr h)⟩
    | .line i, ⟨hi, h⟩ => exact .inr ⟨i, hi, h⟩

/-- **The call's blocks are distinct**: two keys whose blocks are one block of positive size are one
key (the layers' `Vec`s, the layers' buffers, the clones and the lines, each a block of its own). -/
def CallApart (T : Nat) (sc : Scratches) (a : ProductsArgs) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∀ k k' b, KeyBlk T sc a g d k b → KeyBlk T sc a g d k' b → 0 < b.2 → k = k'

/-- **The proof's block is none of the call's** (`CallBlk`): the block of the proof's `Vec` (its
header at `240(ps)`) is another entry of the live blocks than the layers', the clones' and the
scratches' lines. -/
def ProofApart (m0 : MachineData) (T : Nat) (sc : Scratches) (a : ProductsArgs) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∀ h : TranscriptTier.VecHdr, WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240) 8 h.cap.toNat →
    WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240 + 8#64) 8 h.ptr.toNat → ∀ c ∈ h.block 1, ¬CallBlk T sc a g d c

/-- **At a cut from `rt` on**, the transcript the sponge `sp` after the bytes `bytes`, `k` left of
`productsA`, the `ProverState` holding the sponge `held` (`sp`, or within a send the sponge whose
`observed` is `sp`'s): `Base`, `D` (ghost 26) below `64`, `IN_TASK`'s address (ghost 41) the dispatcher's, the
`Leaves`' ghosts (`OnesG`, 420 to 426); at
the runtime's `σ` the live blocks kept but those the call may take (the `Leaves`', the proof's, the
scratches' lines), the pool ready with the scratches' lines now (`PoolNow`), the three clones of
the `ones`, the `ProverState` (`PsAt`), and
tree `t`'s layers (ghosts `120 + 3 t`, `121 + 3 t`, `122 + 3 t`: cap, pointer, length) the stored
layers of the product tree of its leaves, all of them (`L` none, the default) or those below `L`
(`LayersUpTo`); and `X` at `σ`, a cut's own facts about the runtime's state (none by default). -/
structure PR [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (k : Script (List E × List E))
    (sp : Sponge) (bytes : List UInt8) (held : Sponge) (g : Nat → BitVec 64) (d : MachineData)
    (X : RtState → (Nat → BitVec 64) → MachineData → Prop := fun _ _ _ => True) (L : Option Nat := none) :
    Prop where
  base : Base m0 g d
  D : (g 26).toNat = a.D
  D64 : a.D < 64
  task : g taskG = sc.tbs 0 + dtpoff
  ones : OnesG a g
  rest : Rest a k sp bytes
  proofApart : ProofApart m0 T sc a g d
  callApart : CallApart T sc a g d
  rt : ∃ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ d ∧
    (∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live) ∧
    PoolNow σ0 m0 σ T pool wp cell sc (freedB a) d.dmem ∧
    (∀ t : Fin 3, E.CloneOk σ0 m0 σ d (g (E.blkG t)) (a.leaves t).ones) ∧
    PsAt S σ0 m0 T sc a σ (reg m0 .rdx) held bytes d ∧
    (∀ t : Fin 3, ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g (120 + 3 * t.val)) (g (121 + 3 * t.val))
      (g (122 + 3 * t.val)) ls ∧ LayersUpTo L a.D (a.P t) ls) ∧
    X σ g d

/-- **At `rt`**, `R`'s entry (`BL`'s exit): `PR` with the transcript as at the entry. -/
abbrev PRt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) : (Nat → BitVec 64) → MachineData → Prop :=
  PR rt S σ0 m0 T pool wp cell dtpoff sc a (productsA a.D a.P) a.ps.sponge [] a.ps.sponge

/-- **The roots in memory** (at `R.hd2`): tree `t`'s at ghost `132 + t`. -/
def RootsAt (a : ProductsArgs) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∀ t : Fin 3, EsAt d.dmem (g (132 + t.val)) [root a t]

/-- **The roots' lanes** (at `R.cp`): limb `j` of tree `t`'s root at ghost `135 + 3 t + j`. -/
def LaneVals (a : ProductsArgs) (g : Nat → BitVec 64) : Prop :=
  ∀ t j : Fin 3, g (135 + 3 * t.val + j.val) = ((root a t).limb j).lane.toBitVec

/-- **The roots' lanes, the first two roots equal** (from `R.cp`'s leaves on, past the assertion
`roots[0] = roots[1]`). -/
def LanesAt (a : ProductsArgs) (g : Nat → BitVec 64) : Prop :=
  LaneVals a g ∧ root a 0 = root a 1

/-- **The first two roots equal** when their lanes are (`cp`'s leaves' branch). -/
theorem LaneVals.roots {a : ProductsArgs} {g : Nat → BitVec 64} (h : LaneVals a g)
    (hj : ∀ j < 3, g (135 + j) = g (138 + j)) : root a 0 = root a 1 :=
  E.ext fun j => K.lane_injective (UInt64.toBitVec_inj.mp (by
    have h0 := h 0 j
    have h1 := h 1 j
    simp only [Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at h0 h1
    rw [← h0, ← h1, show 135 + 3 + j.val = 138 + j.val by omega]
    exact hj j.val j.isLt))

/-! ## Across writes to the stack -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

open ProverAsm.Transcript.X64Tier (BytesAt.keep FsAt.keep VecHdrAt.keep BytesVecAt.keep BlocksLive.keep)

omit [Host] in
theorem UsizeAt.keep {d d' : DataMem} {R : BitVec 64 → Prop} {x : BitVec 64} {n : Nat} (h : UsizeAt d x n)
    (hs : SameOutside d d' R) (hR : ∀ i < 8, ¬R (x + BitVec.ofNat 64 i)) : UsizeAt d' x n :=
  ⟨h.1, BytesAt.keep h.2 hs fun i hi => hR i (by
    simpa only [toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map, List.length_range] using hi)⟩

omit [Host] in
theorem esBytes_length (xs : List E) : (xs.flatMap E.toBytes).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, LayoutTables.E_toBytes_length, ih, List.length_cons]
    omega

omit [Host] in
theorem EsAt.keep {d d' : DataMem} {R : BitVec 64 → Prop} {x : BitVec 64} {xs : List E} (h : EsAt d x xs)
    (hs : SameOutside d d' R) (hR : ∀ i < 24 * xs.length, ¬R (x + BitVec.ofNat 64 i)) : EsAt d' x xs :=
  ⟨h.1, BytesAt.keep h.2 hs fun i hi => hR i (by rwa [esBytes_length] at hi)⟩

omit [Host] in
/-- The `taken` blocks are arguments' regions. -/
theorem taken_regions {x : BitVec 64} {b : BitVec 64 × Nat} (hb : b ∈ a.taken) (hx : InRange b.1 b.2 x) :
    InRegions (a.regions m0) x :=
  ⟨b, by simp only [ProductsArgs.regions, List.mem_append]; exact .inr hb, hx⟩

omit [Host] in
/-- **A layer across writes** that miss its buffer, live (`hbuf`), and its `Vec` (`hx`). -/
theorem LayerAt.keepF {lines : Nat → BitVec 64 × Nat} {σ : RtState} {d d' : MachineData} {x : BitVec 64}
    {l : List E} (h : LayerAt σ0 m0 T lines a σ d x l) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem)
    (hbuf : ∀ c q, UsizeAt d.dmem x c → UsizeAt d.dmem (off x 8) q.toNat → (q, 24 * c) ∈ σ.live →
      ∀ i < 24 * c, ¬R (q + BitVec.ofNat 64 i))
    (hx : ∀ i < 24, ¬R (x + BitVec.ofNat 64 i)) :
    LayerAt σ0 m0 T lines a σ d' x l := by
  obtain ⟨cap, q, h0, h8, h16, hle, hes, hblk⟩ := h
  refine ⟨cap, q, UsizeAt.keep h0 hs fun i hi => hx i (by omega),
    UsizeAt.keep h8 hs fun i hi => by rw [off, addr_add]; exact hx _ (by omega),
    UsizeAt.keep h16 hs fun i hi => by rw [off, addr_add]; exact hx _ (by omega), hle,
    EsAt.keep hes hs fun i hi => ?_,
    hblk.imp_right fun h => ⟨h.1, h.2.imp_left fun h => h.kept hk⟩⟩
  rcases hblk with hc | ⟨hlv, -⟩
  · subst hc; omega
  · exact hbuf cap q h0 h8 hlv i (by omega)

omit [Host] in
/-- **A layer across writes** that miss memory a call may change at the entry (`hN`), the blocks it
may free (`hA`) and the layer's `Vec` (`hx`): `LayerAt.keepF`. -/
theorem LayerAt.keep {lines : Nat → BitVec 64 × Nat} {σ : RtState} {d d' : MachineData} {x : BitVec 64}
    {l : List E} (h : LayerAt σ0 m0 T lines a σ d x l) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hN : ∀ y, RtMem σ0 T lines m0.dmem y → ¬R y)
    (hA : ∀ y, InRegions (freedB a) y → ¬R y) (hx : ∀ i < 24, ¬R (x + BitVec.ofNat 64 i)) :
    LayerAt σ0 m0 T lines a σ d' x l := by
  refine LayerAt.keepF h hs hk (fun c q u0 u8 _ i hi => ?_) hx
  obtain ⟨cap, q', h0, h8, -, -, -, hblk⟩ := h
  obtain rfl := UsizeAt.unique u0 h0
  obtain rfl : q = q' := BitVec.eq_of_toNat_eq (UsizeAt.unique u8 h8)
  rcases hblk with hc | ⟨-, hn | ht⟩
  · subst hc; omega
  · exact (hn.2.2 i hi).1.elim (hN _) fun h => hA _ (taken_freed h)
  · exact hA _ ⟨_, List.mem_append_left _ ht, inRange_add_self hi⟩

/-- A block of a tree's layers (cap, pointer and length `cap`, `p`, `len`): its `Vec`'s, or a
layer's buffer. -/
abbrev LayBlk (d : MachineData) (cap p len : BitVec 64) (b : BitVec 64 × Nat) : Prop :=
  b = (p, 24 * cap.toNat) ∨ ∃ j < len.toNat, ∃ c q, UsizeAt d.dmem (off p (24 * j)) c ∧
    UsizeAt d.dmem (off (off p (24 * j)) 8) q.toNat ∧ b = (q, 24 * c)

omit [Host] in
/-- **A block of a tree's layers** (`LayBlk`) holds memory a call may change at the entry or a block
it may free; nonempty, it is live. -/
theorem LayersAt.blk {lines : Nat → BitVec 64 × Nat} {σ : RtState} {d : MachineData} {cap p len : BitVec 64}
    {ls : List (Array E)} (h : LayersAt σ0 m0 T lines a σ d cap p len ls) {b : BitVec 64 × Nat}
    (hb : LayBlk d cap p len b) {i : Nat} (hi : i < b.2) :
    (RtMem σ0 T lines m0.dmem (b.1 + BitVec.ofNat 64 i) ∨ InRegions (freedB a) (b.1 + BitVec.ofNat 64 i)) ∧
      b ∈ σ.live := by
  obtain ⟨hl, -, hlive, hnew, hj⟩ := h
  rcases hb with rfl | ⟨j, hj', c, q, u0, u8, rfl⟩
  · exact ⟨(hnew.2.2 i hi).1.imp_right taken_freed, hlive⟩
  rw [hl] at hj'
  obtain ⟨cap', q', h0, h8, -, -, -, hblk⟩ := hj j hj'
  obtain rfl := UsizeAt.unique u0 h0
  obtain rfl : q = q' := BitVec.eq_of_toNat_eq (UsizeAt.unique u8 h8)
  rcases hblk with h0' | ⟨hlv, hn | ht⟩
  · subst h0'
    exact absurd hi (by simp)
  · exact ⟨(hn.2.2 i hi).1.imp_right taken_freed, hlv⟩
  · exact ⟨.inr ⟨_, List.mem_append_left _ ht, inRange_add_self hi⟩, hlv⟩

omit [Host] in
/-- **A tree's layers across writes** that miss its blocks (`LayBlk`), live. -/
theorem LayersAt.keepF {lines : Nat → BitVec 64 × Nat} {σ : RtState} {d d' : MachineData} {cap p len : BitVec 64}
    {ls : List (Array E)} (h : LayersAt σ0 m0 T lines a σ d cap p len ls) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ b, LayBlk d cap p len b → b ∈ σ.live → ∀ i < b.2, ¬R (b.1 + BitVec.ofNat 64 i)) :
    LayersAt σ0 m0 T lines a σ d' cap p len ls := by
  obtain ⟨hl, hc, hlive, hnew, hj⟩ := h
  refine ⟨hl, hc, hlive, hnew.kept hk, fun j hjl => LayerAt.keepF (hj j hjl) hs hk
    (fun c q u0 u8 hlv i hi => hR _ (.inr ⟨j, by rw [hl]; exact hjl, c, q, u0, u8, rfl⟩) hlv i hi) fun i hi => ?_⟩
  rw [off, addr_add]
  exact hR _ (.inl rfl) hlive _ (by omega)

omit [Host] in
/-- **A tree's layers across writes** that miss memory a call may change at the entry (`hN`) and the
blocks it may free (`hA`): `LayersAt.keepF` (`LayersAt.blk`). -/
theorem LayersAt.keep {lines : Nat → BitVec 64 × Nat} {σ : RtState} {d d' : MachineData} {cap p len : BitVec 64}
    {ls : List (Array E)} (h : LayersAt σ0 m0 T lines a σ d cap p len ls) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hN : ∀ y, RtMem σ0 T lines m0.dmem y → ¬R y)
    (hA : ∀ y, InRegions (freedB a) y → ¬R y) : LayersAt σ0 m0 T lines a σ d' cap p len ls :=
  LayersAt.keepF h hs hk fun _ hb _ _ hi hr => (LayersAt.blk h hb hi).1.elim (hN _ · hr) (hA _ · hr)

/-- **A layer across a runtime call** (`RtPost`, the runtime from `σ` to `σ'`, the caller giving it
`G`) entered at `d1` from the local area's base (RSP `l - 8`, `Sr` bytes of stack): its `Vec`'s 24
bytes off the call's footprint and `G` (`hx`); its buffer, a live block, kept live and off `G`
(`hblk`); the runtime's memory before and after the call apart from the live blocks (`LiveApart`),
the callee's stack off the heap. -/
theorem LayerAt.rtCall (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {σ σ' : RtState} {d1 d2 : MachineData}
    (hd : rspOf d1 = l - 8#64) {x : BitVec 64} {ls : List E} (h : LayerAt σ0 m0 T sc.lines a σ d1 x ls)
    (hla : LiveApart σ d1.dmem) {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G d1 d2)
    (hx : ∀ i < 24, ¬RtFoot σ Sr d1 (x + BitVec.ofNat 64 i) ∧ ¬G (x + BitVec.ofNat 64 i))
    (hblk : ∀ cap q, UsizeAt d1.dmem x cap → UsizeAt d1.dmem (off x 8) q.toNat → cap ≠ 0 →
      (q, 24 * cap) ∈ σ.live → (q, 24 * cap) ∈ σ'.live ∧ ∀ i < 24 * cap, ¬G (q + BitVec.ofNat 64 i)) :
    LayerAt σ0 m0 T sc.lines a σ' d2 x ls := by
  obtain ⟨hsv, -, hla', hso, -, -⟩ := hpost
  have hk : Kept d1.dmem d2.dmem := hsv.2
  obtain ⟨cap, q, h0, h8, h16, hle, hes, hb⟩ := h
  have hR : ∀ y, ¬RtFoot σ Sr d1 y → ¬G y →
      ¬(σ.own y ∨ scratch d1 Sr y ∨ G y ∨ (d1.dmem.get? y).isNone) := fun y h1 h2 hr => by
    rcases hr with hr | hr | hr | hr
    · exact h1 (.inl hr)
    · exact h1 (.inr (.inl hr))
    · exact h2 hr
    · exact h1 (.inr (.inr hr))
  have hxw : ∀ {o : Nat}, o + 8 ≤ 24 → ∀ i < 8, ¬(σ.own (off x o + BitVec.ofNat 64 i) ∨
      scratch d1 Sr (off x o + BitVec.ofNat 64 i) ∨ G (off x o + BitVec.ofNat 64 i) ∨
      (d1.dmem.get? (off x o + BitVec.ofNat 64 i)).isNone) := fun ho i hi => by
    rw [off, addr_add]
    exact hR _ (hx _ (by omega)).1 (hx _ (by omega)).2
  refine ⟨cap, q, UsizeAt.keep h0 hso fun i hi => hR _ (hx i (by omega)).1 (hx i (by omega)).2,
    UsizeAt.keep h8 hso (hxw (by decide)), UsizeAt.keep h16 hso (hxw (by decide)), hle,
    EsAt.keep hes hso fun i hi => ?_, ?_⟩
  · rcases hb with hc | ⟨hlv, hn⟩
    · subst hc; omega
    have hc : cap ≠ 0 := by omega
    have hi' : i < 24 * cap := Nat.lt_of_lt_of_le hi (by omega)
    have hheap : RtMem σ0 T sc.lines m0.dmem (q + BitVec.ofNat 64 i) ∨
        InRegions (freedB a) (q + BitVec.ofNat 64 i) :=
      hn.elim (fun hn => (hn.2.2 i hi').1.imp_right taken_freed) fun ht =>
        .inr ⟨_, List.mem_append_left _ ht, inRange_add_self hi'⟩
    rintro (hr | hr | hr | hr)
    · exact hla.1 _ hlv i hi' hr
    · exact rtMemT_not_stack hpre hheap
        (callee_stack hpre hSr hl hd (Nat.lt_of_lt_of_le hr (Nat.le_add_right _ _))).1
    · exact (hblk cap q h0 h8 hc hlv).2 i hi' hr
    · have := (hla.2.2 _ hlv).1 i hi'
      rw [Option.isNone_iff_eq_none.mp hr] at this
      cases this
  · rcases hb with hc | ⟨hlv, hn⟩
    · exact .inl hc
    by_cases hc : cap = 0
    · exact .inl hc
    have hlv' := (hblk cap q h0 h8 hc hlv).1
    exact .inr ⟨hlv', hn.imp_left fun hn =>
      ⟨fun i hi => hk _ (hn.1 i hi), hn.2.1, fun i hi => ⟨(hn.2.2 i hi).1, hla'.1 _ hlv' i hi⟩⟩⟩

/-- **An argument's byte** is no memory a call may change at the entry. -/
theorem regions_not_rtMem (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : InRegions (a.regions m0) x) (h : RtMem σ0 T sc.lines m0.dmem x) : False := by
  rcases h with h | h | h
  · exact regions_not_own hpre hx h
  · have hm := regionsRc_mapped hpre (let ⟨r, hr, hxr⟩ := hx; ⟨r, List.mem_append_left _ hr, hxr⟩)
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm
  · obtain ⟨r, hr, hxr⟩ := hx
    exact line_not_regions hpre (line_blocks h) hr hxr

/-- **An argument's byte** is none `PoolReady` reads. -/
theorem PoolFoot.not_regions (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {q : BitVec 64} (hx : InRegions (a.regions m0) q) (hf : PoolFoot T pool wp cell sc q) : False := by
  obtain ⟨r, hr, hxr⟩ := hx
  have hrs : r ∈ a.regions m0 ++ [(sc.tbs 0 + dtpoff, 1)] ++ ProverAsm.Statement.tlsIndexRegions [tlsIndex] ++
      [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))
  have sh : DispatchReads pool wp T cell m0.dmem q → False := fun hd =>
    (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 q hd).2.2.2 ⟨r, List.mem_append_right _ (List.mem_append_left _ hrs), hxr⟩
  rcases hf with h | h | (h | h | h) | h | ⟨i, hi, h⟩
  · exact sh (.inl (.inl h))
  · exact sh (.inl (.inr (.inl h)))
  · exact sh (.inr (.inl h))
  · exact sh (.inr (.inr (.inl h)))
  · exact sh (.inr (.inr (.inr (.inr h))))
  · exact sh (.inr (.inr (.inr (.inl h))))
  · exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q
      ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩, h⟩ ⟨r, List.mem_append_left _ hrs, hxr⟩

omit [Host] in
/-- **The pool ready now across writes** that keep data memory and miss `PoolReady`'s bytes. -/
theorem PoolNow.keep [Kraken.Labels] {taken : List (BitVec 64 × Nat)} {σ : RtState} {d d' : DataMem}
    (h : Products.PoolNow σ0 m0 σ T pool wp cell sc taken d) (hk : Kept d d') {R : BitVec 64 → Prop}
    (hs : SameOutside d d' R) (hR : ∀ q, R q → ¬PoolFoot T pool wp cell sc q) :
    Products.PoolNow σ0 m0 σ T pool wp cell sc taken d' :=
  let ⟨lines, hr, hl⟩ := h
  ⟨lines, PoolReady.keep hr hk hs hR (fun i hi h0 => (hr.2.2.2 i hi).2.1 h0) fun _ _ _ _ h => h, hl⟩

omit [Host] in
/-- A `Vec`'s bytes: in its block, if any. -/
theorem vec_byte {hv : TranscriptTier.VecHdr} {size len i : Nat} (hle : len ≤ hv.cap.toNat) (hi : i < size * len) :
    ∃ b ∈ hv.block size, InRange b.1 b.2 (hv.ptr + BitVec.ofNat 64 i) := by
  unfold TranscriptTier.VecHdr.block
  split
  · next h => rw [h] at hle; simp at hle; subst hle; omega
  · exact ⟨_, List.mem_singleton_self _, inRange_add_self (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hle))⟩

omit [Host] in
/-- The `ProverState`'s region among the arguments'. -/
theorem ps_mem : (reg m0 .rdx, TranscriptTier.psSize) ∈ a.regions m0 := by
  simp [ProductsArgs.regions, PsArgs.regions]

/-- **The `ProverState`'s region** (at the entry's RDX): apart from the `Leaves`, none of the
blocks the call may free. -/
theorem ps_apart (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) :
    Apart (reg m0 .rdx) 288 (reg m0 .rsi) 288 ∧
      ∀ i < 288, ¬InRegions (freedB a) (reg m0 .rdx + BitVec.ofNat 64 i) := by
  have hP := (List.pairwise_append.mp (List.pairwise_append.mp
    (List.pairwise_append.mp hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2).1).1).1
  simp only [ProductsArgs.regions] at hP
  have hPa := List.pairwise_append.mp hP
  have hPb := List.pairwise_append.mp hPa.1
  have hPc := List.pairwise_cons.mp hPb.2.1
  have hps := ps_mem (m0 := m0) (a := a)
  refine ⟨?_, fun i hi ⟨y, hy, hx⟩ => ?_⟩
  · have := hPb.2.2 (reg m0 .rsi, 3 * leavesBytes) (by simp) _ (List.mem_cons_self ..)
    unfold Apart at this ⊢
    unfold leavesBytes at this
    exact this.symm
  · have hap : Apart (reg m0 .rdx) TranscriptTier.psSize y.1 y.2 := by
      simp only [freedB, List.mem_append] at hy
      rcases hy with hy | hy
      · exact hPa.2.2 _ (List.mem_append_right _ (List.mem_cons_self ..)) y hy
      · exact hPc.1 y (List.mem_append_left _ (List.mem_append_left _ hy))
    exact not_both (region_ok hpre hps).1 (region_ok hpre (freed_mem hy)).1 hap (inRange_add_self hi) hx

omit [Host] in
/-- A byte `i ≥ n` past `a` is not among the `n` from `a`. -/
theorem not_inRange_past {a : BitVec 64} {n i : Nat} (hi : n ≤ i) (h2 : i < 2 ^ 64) :
    ¬InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
  omega

/-- **The `ProverState` across writes to the stack, to its sponge's 240 bytes and to bytes `W`**
missing its 288 bytes, its blocks' (`hWb`, for each proof's `Vec` `pv` it may hold) and the round
constants', holding the sponge `sp'` after them. -/
theorem PsAt.frameW (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {d d' : MachineData} {sp sp' : Sponge} {bytes : List UInt8} (h : PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp bytes d)
    {R W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, R x → scratchRet m0 S x ∨ InRange (reg m0 .rdx) 240 x ∨ W x)
    (hWps : ∀ i < 288, ¬W (reg m0 .rdx + BitVec.ofNat 64 i))
    (hWb : ∀ pv : TranscriptTier.VecHdr,
      TranscriptTier.ProverStateAt σ d.dmem (reg m0 .rdx) sp (a.ps.proof ++ bytes) a.ps.openings
        { a.ps.heap with proof := pv } →
      (pv.block 1 = a.ps.proofBlock ∨ ∀ b ∈ pv.block 1, Handed S σ0 σ (a.freed T sc) m0 d b.1 b.2) →
      ∀ b ∈ ({ a.ps.heap with proof := pv } : TranscriptTier.PsHeap).blocks, ∀ y, InRange b.1 b.2 y → ¬W y)
    (hWrc : ∀ i < TranscriptTier.rcSize, ¬W (TranscriptTier.rcAddr + BitVec.ofNat 64 i))
    (hfs : TranscriptTier.FsAt d'.dmem (reg m0 .rdx) sp') :
    PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp' bytes d' := by
  obtain ⟨pv, hP, hprov, hrcAt⟩ := h
  have hW := hWb pv hP hprov
  obtain ⟨-, hpf, hoh, hob, hsl, hslots, hdj⟩ := hP
  have hps := ps_mem (m0 := m0) (a := a)
  have hnw : NoWrap (reg m0 .rdx) 288 := (region_ok hpre hps).1
  have hsz : TranscriptTier.psSize = 288 := rfl
  have hvs : TranscriptTier.vecSize = 24 := rfl
  /- the bytes from 240 on: off the stack, past the sponge -/
  have hpsR : ∀ i, 240 ≤ i → i < 288 → ¬R (reg m0 .rdx + BitVec.ofNat 64 i) := fun i h1 h2 hr => by
    rcases hR _ hr with h | h | h
    · exact regions_not_stack hpre ⟨_, hps, inRange_add_self h2⟩ h
    · exact not_inRange_past h1 (by unfold NoWrap at hnw; omega) h
    · exact hWps i h2 h
  /- a block's bytes: the entry's blocks' off the stack, the blocks' now apart from the `ProverState` -/
  have hreg : ∀ b ∈ a.ps.heap.blocks, ∀ y, InRange b.1 b.2 y →
      InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) y := fun b hb y hy =>
    ⟨b, List.mem_append_left _ (by
      simp only [ProductsArgs.regions, List.mem_append]
      exact .inl (.inr (List.mem_cons_of_mem _ hb))), hy⟩
  have hstk : ∀ b ∈ a.ps.heap.blocks, ∀ y, InRange b.1 b.2 y → ¬scratchRet m0 S y := fun b hb y hy =>
    regionsRc_not_stack hpre (hreg b hb y hy)
  have hsp : ∀ b ∈ ({ a.ps.heap with proof := pv } : TranscriptTier.PsHeap).blocks, ∀ y, InRange b.1 b.2 y →
      ¬InRange (reg m0 .rdx) 240 y := fun b hb y hy h =>
    not_both hnw (hdj.1 b (List.mem_cons_of_mem _ hb)) ((List.pairwise_cons.mp hdj.2).1 b hb)
      (show _ < 288 from Nat.lt_of_lt_of_le h (by decide)) hy
  have hheap : ∀ b ∈ a.ps.heap.blocks, b ∈ ({ a.ps.heap with proof := pv } : TranscriptTier.PsHeap).blocks →
      ∀ y, InRange b.1 b.2 y → ¬R y := fun b hb hb' y hy hr => by
    rcases hR y hr with h | h | h
    · exact hstk b hb y hy h
    · exact hsp b hb' y hy h
    · exact hW b hb' y hy h
  refine ⟨pv, ⟨hfs, BytesVecAt.keep hpf hk hs
      (fun i hi => by rw [addr_add]; exact hpsR _ (by show 240 ≤ 240 + i; omega) (by show 240 + i < 288; omega)) fun i hi => ?_,
    VecHdrAt.keep hoh hs (fun i hi => by rw [addr_add]; exact hpsR _ (by show 240 ≤ 264 + i; omega) (by show 264 + i < 288; omega)),
    BlocksLive.keep hob hk, hsl,
    fun i hi hsi => BytesVecAt.keep (hslots i hi hsi) hk hs (fun j hj => ?_) fun j hj => ?_, hdj⟩,
    hprov.imp_right fun h b hb => ?_, BytesAt.keep hrcAt hs fun i hi hr => ?_⟩
  · obtain ⟨b, hb, hx⟩ := vec_byte (size := 1) (len := (a.ps.proof ++ bytes).length) (i := i) hpf.1.2.2.2 (by omega)
    have hb' : b ∈ ({ a.ps.heap with proof := pv } : TranscriptTier.PsHeap).blocks :=
      List.mem_append_left _ (List.mem_append_left _ hb)
    intro hr
    have e : b.1 + BitVec.ofNat 64 (pv.ptr + BitVec.ofNat 64 i - b.1).toNat = pv.ptr + BitVec.ofNat 64 i := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rcases hR _ hr with hr | hr | hr
    · rcases hprov with he | hh
      · rw [he] at hb
        exact hstk b (List.mem_append_left _ (List.mem_append_left _ hb)) _ hx hr
      · have := (hh b hb).2.2 _ hx
        rw [e] at this
        exact this.2.2 hr
    · exact hsp b hb' _ hx hr
    · exact hW b hb' _ hx hr
  · rw [addr_add]
    have hlt : i < a.ps.heap.openings.cap.toNat := Nat.lt_of_lt_of_le hi hoh.2.2.2
    obtain ⟨b, hb, hx⟩ := vec_byte (size := TranscriptTier.vecSize) (len := i + 1) hlt (by
      show TranscriptTier.vecSize * i + j < TranscriptTier.vecSize * (i + 1)
      rw [hvs] at *; omega)
    exact hheap b (List.mem_append_left _ (List.mem_append_right _ hb))
      (List.mem_append_left _ (List.mem_append_right _ hb)) _ hx
  · obtain ⟨b, hb, hx⟩ := vec_byte (size := 1) (len := a.ps.openings[i].length) (i := j) (hslots i hi hsi).1.2.2.2 (by omega)
    exact hheap b (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hsi, hb⟩))
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hsi, hb⟩)) _ hx
  · obtain ⟨hm, hnw', hb'⟩ := h b hb
    exact ⟨fun i hi => hk _ (hm i hi), hnw', hb'⟩
  · have hx : InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)])
        (TranscriptTier.rcAddr + BitVec.ofNat 64 i) :=
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), inRange_add_self hi⟩
    rcases hR _ hr with h | h | h
    · exact regionsRc_not_stack hpre hx h
    rotate_left
    · exact hWrc i hi h
    · have hP := (List.pairwise_append.mp hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2).2.2 _
        (show _ ∈ a.regions m0 ++ [(sc.tbs 0 + dtpoff, 1)] ++ ProverAsm.Statement.tlsIndexRegions [tlsIndex] from
          List.mem_append_left _ (List.mem_append_left _ hps)) _ (List.mem_singleton_self _)
      obtain ⟨⟨hnwr, -⟩, -, -⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _
        (List.mem_append_right _ (List.mem_singleton_self (TranscriptTier.rcAddr, TranscriptTier.rcSize)))
      exact not_both hnw hnwr hP (show _ < 288 from Nat.lt_of_lt_of_le h (by decide)) (inRange_add_self hi)

/-- **The `ProverState` across writes to the stack, to its sponge's 240 bytes and off the heap** (none
of the runtime's at the entry, data memory then, no argument's, round constant's or entry line's
byte), holding the sponge `sp'` after them: `PsAt.frameW`. Its blocks are arguments' or blocks
handed out during the call, of the runtime's, unmapped or freed bytes at the entry. -/
theorem PsAt.frameT (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {d d' : MachineData} {sp sp' : Sponge} {bytes : List UInt8} (h : PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp bytes d)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, R x → scratchRet m0 S x ∨ InRange (reg m0 .rdx) 240 x ∨
      (¬σ0.own x ∧ ¬Unm m0 x ∧ ¬InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) x ∧
        ¬InRegions (sc.blocks T) x))
    (hfs : TranscriptTier.FsAt d'.dmem (reg m0 .rdx) sp') :
    PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp' bytes d' := by
  have hrgn : ∀ y, InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) y →
      ¬(¬σ0.own y ∧ ¬Unm m0 y ∧ ¬InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) y ∧
        ¬InRegions (sc.blocks T) y) := fun y hy h => h.2.2.1 hy
  refine h.frameW hpre hs hk hR (fun i hi => hrgn _ ⟨_, List.mem_append_left _ ps_mem, inRange_add_self hi⟩)
    (fun pv _ hprov b hb y hy hr => ?_)
    (fun i hi => hrgn _ ⟨_, List.mem_append_right _ (List.mem_singleton_self _), inRange_add_self hi⟩) hfs
  rcases List.mem_append.mp hb with hb | hb
  · rcases List.mem_append.mp hb with hb | hb
    · rcases hprov with he | hh
      · rw [he] at hb
        exact hrgn y ⟨b, List.mem_append_left _ (by
          simp only [ProductsArgs.regions, List.mem_append]
          exact .inl (.inr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hb))))), hy⟩ hr
      obtain ⟨j, hj, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hy
      rcases ((hh b hb).2.2 j hj).1 with h | h | ⟨c, hc, hxc⟩
      · exact hr.1 h
      · exact hr.2.1 h
      · rcases List.mem_append.mp hc with hc | hc
        · exact hr.2.2.1 ⟨c, List.mem_append_left _ (freed_mem hc), hxc⟩
        · exact hr.2.2.2 ⟨c, hc, hxc⟩
    · exact hrgn y ⟨b, List.mem_append_left _ (by
        simp only [ProductsArgs.regions, List.mem_append]
        exact .inl (.inr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hb))))), hy⟩ hr
  · exact hrgn y ⟨b, List.mem_append_left _ (by
      simp only [ProductsArgs.regions, List.mem_append]
      exact .inl (.inr (List.mem_cons_of_mem _ (List.mem_append_right _ hb)))), hy⟩ hr

/-- **The `ProverState` across writes to the stack and to its sponge's 240 bytes** (`PsAt.frameT`),
holding the sponge `sp'` after them. -/
theorem PsAt.frame (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {d d' : MachineData} {sp sp' : Sponge} {bytes : List UInt8} (h : PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp bytes d)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, R x → scratchRet m0 S x ∨ InRange (reg m0 .rdx) 240 x) (hfs : TranscriptTier.FsAt d'.dmem (reg m0 .rdx) sp') :
    PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp' bytes d' :=
  h.frameT hpre hs hk (fun x hr => (hR x hr).imp_right .inl) hfs

/-- **The `ProverState` across writes to the stack.** -/
theorem PsAt.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {d d' : MachineData} {sp : Sponge} {bytes : List UInt8} (h : PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp bytes d)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, R x → scratchRet m0 S x) :
    PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp bytes d' :=
  let ⟨_, ⟨hfs, _⟩, _⟩ := h
  h.frame hpre hs hk (fun x hr => .inl (hR x hr)) (FsAt.keep hfs hs fun i hi hr =>
    regions_not_stack hpre ⟨_, ps_mem, inRange_add_self (Nat.lt_of_lt_of_le hi (by show 240 ≤ 288; decide))⟩ (hR _ hr))

/-- **A round constants' byte is no argument's.** -/
theorem rc_not_regions (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : InRange TranscriptTier.rcAddr TranscriptTier.rcSize x) : ¬InRegions (a.regions m0) x := by
  rintro ⟨r, hr, hxr⟩
  have hP := (List.pairwise_append.mp hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2).2.2 _
    (show r ∈ a.regions m0 ++ [(sc.tbs 0 + dtpoff, 1)] ++ ProverAsm.Statement.tlsIndexRegions [tlsIndex] from
      List.mem_append_left _ (List.mem_append_left _ hr)) _ (List.mem_singleton_self _)
  obtain ⟨⟨hnwr, -⟩, -, -⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _
    (List.mem_append_right _ (List.mem_singleton_self (TranscriptTier.rcAddr, TranscriptTier.rcSize)))
  exact not_both (region_ok hpre hr).1 hnwr hP hxr hx

/-- **The `ProverState`'s 288 bytes and the round constants' are in the heap of no call**: not
memory a call may change at the entry, in no block it may free. -/
theorem psRc_not_heap (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : InRange (reg m0 .rdx) 288 x ∨ InRange TranscriptTier.rcAddr TranscriptTier.rcSize x) :
    ¬(RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) := by
  intro hh
  rcases hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
    exact hh.elim (regions_not_rtMem hpre ⟨_, ps_mem, hx⟩) ((ps_apart hpre).2 i hi)
  have hrc : InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) x :=
    ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hx⟩
  rcases hh with (h | h | ⟨i, hi, h⟩) | h
  · exact regionsRc_not_own hpre hrc h
  · have := regionsRc_mapped hpre hrc
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this
  · exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (blocks_regions (line_blocks ⟨i, hi, h⟩))
      ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)), hx⟩
  · exact rc_not_regions hpre hx (freed_regions h)

/-- **The `ProverState`'s 288 bytes and the round constants' are none of the runtime's** along the
call (`RtAtM`, `psRc_not_heap`). -/
theorem psRc_not_own (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {d : MachineData} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d) {x : BitVec 64}
    (hx : InRange (reg m0 .rdx) 288 x ∨ InRange TranscriptTier.rcAddr TranscriptTier.rcSize x) : ¬σ.own x :=
  fun ho => psRc_not_heap hpre hx (hrt.2.2 _ ho)

/-- **The `ProverState` across a runtime call** (`RtPost`, the runtime from `σ` to `σ'`, the caller
giving it `G`) entered at `d1` from the local area's base (RSP `l - 8`, `Sr` bytes of stack), the
runtime at `σ` along the call (`RtAtM`), that keeps the live blocks of `F` (`hkl`), the state's
blocks among them (`hF`, the proof's `Vec` read at `240`): its bytes and its blocks', live, are none
of the runtime's, data memory and off the stack; `G` misses the state's 288 bytes, the round
constants and the live blocks of `F`. -/
theorem PsAt.rtCallF (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {σ σ' : RtState} {d1 d2 : MachineData}
    (hd : rspOf d1 = l - 8#64) {sp : Sponge} {bytes : List UInt8}
    (h : PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp bytes d1) (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1)
    {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G d1 d2) {F : BitVec 64 × Nat → Prop}
    (hkl : ∀ b ∈ σ.live, F b → b ∈ σ'.live)
    (hF : ∀ pv : TranscriptTier.VecHdr, WordAt d1.dmem (reg m0 .rdx + BitVec.ofNat 64 240) 8 pv.cap.toNat →
      WordAt d1.dmem (reg m0 .rdx + BitVec.ofNat 64 240 + 8#64) 8 pv.ptr.toNat →
      ∀ b ∈ ({ a.ps.heap with proof := pv } : TranscriptTier.PsHeap).blocks, F b)
    (hG : ∀ x, G x → ¬(InRange (reg m0 .rdx) 288 x ∨ InRange TranscriptTier.rcAddr TranscriptTier.rcSize x) ∧
      ∀ b ∈ σ.live, F b → ¬InRange b.1 b.2 x) :
    PsAt S σ0 m0 T sc a σ' (reg m0 .rdx) sp bytes d2 := by
  have hla' := hpost.2.2.1
  have hso := hpost.2.2.2.1
  have hk : Kept d1.dmem d2.dmem := hpost.1.2
  have hla : LiveApart σ d1.dmem := hrt.2.1.1
  obtain ⟨pv, hP, hprov, hrcAt⟩ := h
  have hFb := hF pv hP.2.1.1.1 hP.2.1.1.2.1
  have hstk : ∀ y, scratch d1 Sr y → scratchRet m0 S y := fun y hy =>
    (callee_stack hpre hSr hl hd (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ _))).1
  /- the blocks: the entry's, off the stack, or the proof's handed out during the call -/
  have hblk : ∀ b ∈ ({ a.ps.heap with proof := pv } : TranscriptTier.PsHeap).blocks, ∀ y, InRange b.1 b.2 y →
      ¬scratchRet m0 S y := fun b hb y hy => by
    have hent : b ∈ a.ps.heap.blocks → ¬scratchRet m0 S y := fun hb => regions_not_stack hpre ⟨b, by
      simp only [ProductsArgs.regions, List.mem_append]
      exact .inl (.inr (List.mem_cons_of_mem _ hb)), hy⟩
    simp only [TranscriptTier.PsHeap.blocks, List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · rcases hprov with he | hh
      · exact hent (by
          simp only [TranscriptTier.PsHeap.blocks, List.mem_append]
          exact .inl (.inl (by rw [show a.ps.heap.proof.block 1 = pv.block 1 from he.symm]; exact hb)))
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hy
        exact ((hh b hb).2.2 i hi).2.2
    · exact hent (by simp only [TranscriptTier.PsHeap.blocks, List.mem_append]; exact .inl (.inr hb))
    · exact hent (by simp only [TranscriptTier.PsHeap.blocks, List.mem_append]; exact .inr hb)
  have hlive := ProverAsm.Transcript.X64Tier.ProverStateAt.mapped hP
  have hbl := ProverAsm.Transcript.X64Tier.ProverStateAt.live hP
  have hR : ∀ p, InRegions ((reg m0 .rdx, TranscriptTier.psSize) ::
      ({ a.ps.heap with proof := pv } : TranscriptTier.PsHeap).blocks) p →
      ¬(σ.own p ∨ scratch d1 Sr p ∨ G p ∨ (d1.dmem.get? p).isNone) := by
    rintro p ⟨b, hb, hp⟩ hr
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hp
    have hmap := hlive b hb i hi
    rcases List.mem_cons.mp hb with rfl | hb'
    · have hps : InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)])
          (reg m0 .rdx + BitVec.ofNat 64 i) := ⟨_, List.mem_append_left _ ps_mem, hp⟩
      rcases hr with hr | hr | hr | hr
      · exact psRc_not_own hpre hrt (.inl hp) hr
      · exact regionsRc_not_stack hpre hps (hstk _ hr)
      · exact (hG _ hr).1 (.inl hp)
      · rw [Option.isNone_iff_eq_none.mp hr] at hmap; cases hmap
    · rcases hr with hr | hr | hr | hr
      · exact hla.1 b (hbl b hb') i hi hr
      · exact hblk b hb' _ hp (hstk _ hr)
      · exact (hG _ hr).2 b (hbl b hb') (hFb b hb') hp
      · rw [Option.isNone_iff_eq_none.mp hr] at hmap; cases hmap
  have hpb : ∀ b ∈ pv.block 1, b ∈ σ'.live := fun b hb =>
    have hb' := List.mem_append_left _ (List.mem_append_left _ hb)
    hkl b (hbl b hb') (hFb b hb')
  refine ⟨pv, ProverAsm.Transcript.X64Tier.ProverStateAt.keepF hP (fun b hb hl => hkl b hl (hFb b hb)) hk hso hR,
    hprov.imp_right fun hh b hb => ⟨fun i hi => hk _ ((hh b hb).1 i hi), (hh b hb).2.1, fun i hi =>
      ⟨((hh b hb).2.2 i hi).1, hla'.1 b (hpb b hb) i hi, ((hh b hb).2.2 i hi).2.2⟩⟩,
    BytesAt.keep hrcAt hso fun i hi hr => ?_⟩
  have hlen : ProverAsm.Statement.Keccak.rcBytes.length = TranscriptTier.rcSize :=
    ProverAsm.Keccak.X64.Scalar.rcBytes_length
  have hx : InRange TranscriptTier.rcAddr TranscriptTier.rcSize (TranscriptTier.rcAddr + BitVec.ofNat 64 i) :=
    inRange_add_self (hlen ▸ hi)
  have hrc : InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)])
      (TranscriptTier.rcAddr + BitVec.ofNat 64 i) := ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hx⟩
  rcases hr with hr | hr | hr | hr
  · exact psRc_not_own hpre hrt (.inr hx) hr
  · exact regionsRc_not_stack hpre hrc (hstk _ hr)
  · exact (hG _ hr).1 (.inr hx)
  · rw [hrcAt i hi] at hr; cases hr

/-- **The `ProverState` across a runtime call** that keeps the live blocks (`PsAt.rtCallF`), `G`
missing the arguments, the round constants and the live blocks. -/
theorem PsAt.rtCall (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {σ σ' : RtState} {d1 d2 : MachineData}
    (hd : rspOf d1 = l - 8#64) {sp : Sponge} {bytes : List UInt8}
    (h : PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp bytes d1) (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1)
    {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G d1 d2) (hkl : KeepsLive σ σ')
    (hG : ∀ x, G x → ¬InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) x ∧
      ¬InRegions σ.live x) :
    PsAt S σ0 m0 T sc a σ' (reg m0 .rdx) sp bytes d2 :=
  PsAt.rtCallF hpre hSr hl hd h hrt hpost (F := fun _ => True) (fun b hb _ => hkl b hb)
    (fun _ _ _ _ _ => trivial) fun x hx => ⟨fun h => (hG x hx).1 (h.elim
      (fun h => ⟨_, List.mem_append_left _ ps_mem, h⟩) fun h => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h⟩),
      fun b hb _ hin => (hG x hx).2 ⟨b, hb, hin⟩⟩

/-- **A live block handed out during the call** (`NewBlkM`) is off a runtime call's footprint
(`RtFoot`), entered at `d1` from the local area's base: none of the runtime's (`LiveApart`), off the
stack, data memory. -/
theorem blk_not_foot (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {σ : RtState} {d1 : MachineData}
    (hd : rspOf d1 = l - 8#64) (hla : LiveApart σ d1.dmem) {p : BitVec 64} {n : Nat} (hlv : (p, n) ∈ σ.live)
    (hnew : NewBlkM σ0 m0 T sc.lines (freedB a) σ d1 p n) {i : Nat} (hi : i < n) :
    ¬RtFoot σ Sr d1 (p + BitVec.ofNat 64 i) := by
  rintro (h | h | h)
  · exact hla.1 _ hlv i hi h
  · exact rtMemT_not_stack hpre (hnew.2.2 i hi).1
      (callee_stack hpre hSr hl hd (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))).1
  · have := hnew.1 i hi
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **A tree's layers across a runtime call** (`LayerAt.rtCall`) that keeps the live blocks of `F`,
the layers' `Vec`'s block and each layer's buffer among them (`hF`), `G` missing those of their bytes
that are memory a call may change at the entry or in a block it may free. -/
theorem LayersAt.rtCallF (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {σ σ' : RtState} {d1 d2 : MachineData}
    (hd : rspOf d1 = l - 8#64) {cap p len : BitVec 64} {ls : List (Array E)}
    (h : LayersAt σ0 m0 T sc.lines a σ d1 cap p len ls) (hla : LiveApart σ d1.dmem) {G : BitVec 64 → Prop}
    (hpost : RtPost rt Sr σ σ' G d1 d2) {F : BitVec 64 × Nat → Prop} (hF : ∀ b, LayBlk d1 cap p len b → F b)
    (hkl : ∀ b ∈ σ.live, F b → b ∈ σ'.live)
    (hG : ∀ x, G x → (RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) → ∀ b ∈ σ.live, F b →
      ¬InRange b.1 b.2 x) :
    LayersAt σ0 m0 T sc.lines a σ' d2 cap p len ls := by
  obtain ⟨hlen, hc, hlive, hnew, hj⟩ := h
  have hla' := hpost.2.2.1
  have hF0 := hF _ (.inl rfl)
  have hlv' := hkl _ hlive hF0
  refine ⟨hlen, hc, hlv', ⟨fun i hi => hpost.1.2 _ (hnew.1 i hi), hnew.2.1,
    fun i hi => ⟨(hnew.2.2 i hi).1, hla'.1 _ hlv' i hi⟩⟩, fun j hjl => ?_⟩
  obtain ⟨cap', q', u0, u8, -, -, -, hblk⟩ := hj j hjl
  refine LayerAt.rtCall hpre hSr hl hd (hj j hjl) hla hpost (fun i hi => ?_) fun c q h0 h8 _ hlv => ?_
  · have hi' : 24 * j + i < 24 * cap.toNat := by omega
    rw [off, addr_add]
    exact ⟨blk_not_foot hpre hSr hl hd hla hlive (hnew.mono fun _ => taken_freed) hi',
      fun hg => hG _ hg ((hnew.2.2 _ hi').1.imp_right taken_freed) _ hlive hF0 (inRange_add_self hi')⟩
  · obtain rfl := UsizeAt.unique h0 u0
    obtain rfl : q = q' := BitVec.eq_of_toNat_eq (UsizeAt.unique h8 u8)
    have hFb := hF _ (.inr ⟨j, by rw [hlen]; exact hjl, c, q, h0, h8, rfl⟩)
    refine ⟨hkl _ hlv hFb, fun i hi hg => hG _ hg ?_ _ hlv hFb (inRange_add_self hi)⟩
    rcases hblk with h0' | ⟨-, hn | ht⟩
    · subst h0'; omega
    · exact (hn.2.2 i hi).1.imp_right taken_freed
    · exact .inr ⟨_, List.mem_append_left _ ht, inRange_add_self hi⟩

/-- **A tree's layers across a runtime call** (`LayersAt.rtCallF`) that keeps the live blocks, `G`
missing them. -/
theorem LayersAt.rtCall (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {σ σ' : RtState} {d1 d2 : MachineData}
    (hd : rspOf d1 = l - 8#64) {cap p len : BitVec 64} {ls : List (Array E)}
    (h : LayersAt σ0 m0 T sc.lines a σ d1 cap p len ls) (hla : LiveApart σ d1.dmem) {G : BitVec 64 → Prop}
    (hpost : RtPost rt Sr σ σ' G d1 d2) (hkl : KeepsLive σ σ') (hG : ∀ x, G x → ¬InRegions σ.live x) :
    LayersAt σ0 m0 T sc.lines a σ' d2 cap p len ls :=
  LayersAt.rtCallF hpre hSr hl hd h hla hpost (F := fun _ => True) (fun _ _ => trivial) (fun b hb _ => hkl b hb)
    fun x hx _ b hb _ hin => hG x hx ⟨b, hb, hin⟩

omit [Host] in
/-- **The proof's block apart from a block of the call's**: different live entries
(`LiveDisjoint`). -/
theorem ProofApart.apart {g : Nat → BitVec 64} {d : MachineData} (h : ProofApart m0 T sc a g d) {σ : RtState}
    (hla : LiveApart σ d.dmem) {pv : TranscriptTier.VecHdr} {len : Nat}
    (hv : TranscriptTier.VecHdrAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240) pv len)
    (hpl : TranscriptTier.BlocksLive σ d.dmem (pv.block 1)) {b : BitVec 64 × Nat} (hb : CallBlk T sc a g d b)
    (hbl : b ∈ σ.live) : ∀ c ∈ pv.block 1, Apart c.1 c.2 b.1 b.2 := fun c hc =>
  haveI : Std.Symm fun b b' : BitVec 64 × Nat => Apart b.1 b.2 b'.1 b'.2 :=
    ⟨fun _ _ h => ProverAsm.Transcript.X64Tier.Apart.symm h⟩
  hla.2.1.forall (hpl c hc).1 hbl fun e => h pv hv.1 hv.2.1 c hc (e ▸ hb)

omit [Host] in
/-- **The block from a key across writes** that miss the words `k` reads: a layer's words for
`k = .lvl t j` (`hlay`), a scratch cell's capacity and pointer for `k = .line i` (`hcell`), under
ghosts that keep the layers' and the clones': the block from `k` after them was the block from `k`
before. -/
theorem KeyBlk.frameK {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hg : ∀ j, ((∃ t, j = E.blkG t) ∨ (120 ≤ j ∧ j < 129)) → g' j = g j)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) {k : BlkKey}
    (hlay : ∀ (t : Fin 3) j, k = .lvl t j → j < (g (122 + 3 * t.val)).toNat → ∀ i < 16,
      ¬R (off (g (121 + 3 * t.val)) (24 * j) + BitVec.ofNat 64 i))
    (hcell : ∀ i, k = .line i → i < T → ∀ o, 8 ≤ o → o < 24 →
      ¬R (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o))
    {c : BitVec 64 × Nat} (hcb : KeyBlk T sc a g' d' k c) : KeyBlk T sc a g d k c := by
  have hs' : SameOutside d'.dmem d.dmem R := fun p hp => (hs p hp).symm
  have e0 (t : Fin 3) := hg (120 + 3 * t.val) (.inr ⟨by omega, by omega⟩)
  have e1 (t : Fin 3) := hg (121 + 3 * t.val) (.inr ⟨by omega, by omega⟩)
  have e2 (t : Fin 3) := hg (122 + 3 * t.val) (.inr ⟨by omega, by omega⟩)
  match k, hcb with
  | .vec t, hcb => show c = _; rw [← e0, ← e1]; exact hcb
  | .clone t, hcb => show _ ∧ c = _; rw [← hg (E.blkG t) (.inl ⟨t, rfl⟩)]; exact hcb
  | .lvl t j, ⟨hj, cap, q, hc0, hc8, he⟩ =>
    rw [e1 t] at hc0 hc8
    rw [e2 t] at hj
    refine ⟨hj, cap, q, UsizeAt.keep hc0 hs' fun i hi => hlay t j rfl hj i (by omega),
      UsizeAt.keep hc8 hs' fun i hi => ?_, he⟩
    rw [off, addr_add]
    exact hlay t j rfl hj _ (by omega)
  | .line i, ⟨hi, cap, q, h8, h16, hcap, he⟩ =>
    refine ⟨hi, cap, q, ProverAsm.Transcript.X64Tier.WordAt.keep h8 hs' fun j hj => ?_,
      ProverAsm.Transcript.X64Tier.WordAt.keep h16 hs' fun j hj => ?_, hcap, he⟩
    · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
      exact hcell i rfl hi _ (by omega) (by omega)
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
      exact hcell i rfl hi _ (by omega) (by omega)

omit [Host] in
/-- **The block from a key across writes** that miss the layers' `Vec`s' words (`hlay`) and the
scratch cells' capacities and pointers (`hcell`) (`KeyBlk.frameK`). -/
theorem KeyBlk.frame {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hg : ∀ j, ((∃ t, j = E.blkG t) ∨ (120 ≤ j ∧ j < 129)) → g' j = g j)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hlay : ∀ t : Fin 3, ∀ j < (g (122 + 3 * t.val)).toNat, ∀ i < 16,
      ¬R (off (g (121 + 3 * t.val)) (24 * j) + BitVec.ofNat 64 i))
    (hcell : ∀ i < T, ∀ o, 8 ≤ o → o < 24 → ¬R (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o))
    {k : BlkKey} {c : BitVec 64 × Nat} (hcb : KeyBlk T sc a g' d' k c) : KeyBlk T sc a g d k c :=
  KeyBlk.frameK hg hs (fun t j _ => hlay t j) (fun i _ => hcell i) hcb

omit [Host] in
/-- **A block of the call's across writes** (`KeyBlk.frame`): a block of the call's after them was
one before. -/
theorem CallBlk.frame {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hg : ∀ j, ((∃ t, j = E.blkG t) ∨ (120 ≤ j ∧ j < 129)) → g' j = g j)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hlay : ∀ t : Fin 3, ∀ j < (g (122 + 3 * t.val)).toNat, ∀ i < 16,
      ¬R (off (g (121 + 3 * t.val)) (24 * j) + BitVec.ofNat 64 i))
    (hcell : ∀ i < T, ∀ o, 8 ≤ o → o < 24 → ¬R (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o))
    {c : BitVec 64 × Nat} (hcb : CallBlk T sc a g' d' c) : CallBlk T sc a g d c :=
  have ⟨k, h⟩ := callBlk_iff.mp hcb
  callBlk_iff.mpr ⟨k, KeyBlk.frame hg hs hlay hcell h⟩

omit [Host] in
/-- **`CallApart` across writes** (`KeyBlk.frame`). -/
theorem CallApart.frame {g g' : Nat → BitVec 64} {d d' : MachineData} (h : CallApart T sc a g d)
    (hg : ∀ j, ((∃ t, j = E.blkG t) ∨ (120 ≤ j ∧ j < 129)) → g' j = g j)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hlay : ∀ t : Fin 3, ∀ j < (g (122 + 3 * t.val)).toNat, ∀ i < 16,
      ¬R (off (g (121 + 3 * t.val)) (24 * j) + BitVec.ofNat 64 i))
    (hcell : ∀ i < T, ∀ o, 8 ≤ o → o < 24 → ¬R (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o)) :
    CallApart T sc a g' d' := fun k k' b hk hk' hpos =>
  h k k' b (KeyBlk.frame hg hs hlay hcell hk) (KeyBlk.frame hg hs hlay hcell hk') hpos

omit [Host] in
/-- **`ProofApart` across writes** that miss the proof's header (`hhdr`), the layers' `Vec`s'
words (`hlay`) and the scratch cells' capacities and pointers (`hcell`), under ghosts that keep the
layers' and the clones' (`CallBlk.frame`). -/
theorem ProofApart.frame {g g' : Nat → BitVec 64} {d d' : MachineData} (h : ProofApart m0 T sc a g d)
    (hg : ∀ j, ((∃ t, j = E.blkG t) ∨ (120 ≤ j ∧ j < 129)) → g' j = g j)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hhdr : ∀ i < 16, ¬R (reg m0 .rdx + BitVec.ofNat 64 (240 + i)))
    (hlay : ∀ t : Fin 3, ∀ j < (g (122 + 3 * t.val)).toNat, ∀ i < 16,
      ¬R (off (g (121 + 3 * t.val)) (24 * j) + BitVec.ofNat 64 i))
    (hcell : ∀ i < T, ∀ o, 8 ≤ o → o < 24 → ¬R (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o)) :
    ProofApart m0 T sc a g' d' := by
  have hs' : SameOutside d'.dmem d.dmem R := fun p hp => (hs p hp).symm
  intro hv w0 w8 c hc hcb
  exact h hv (ProverAsm.Transcript.X64Tier.WordAt.keep w0 hs' fun i hi => by rw [addr_add]; exact hhdr i (by omega))
    (ProverAsm.Transcript.X64Tier.WordAt.keep w8 hs' fun i hi => by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, addr_add]; exact hhdr _ (by omega)) c hc
    (CallBlk.frame hg hs hlay hcell hcb)

/-- **The proof's header** (`240(ps)`, 16 bytes) is neither the stack nor the sponge's. -/
theorem psHdr_not (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {R : BitVec 64 → Prop}
    (hR : ∀ x, R x → scratchRet m0 S x ∨ InRange (reg m0 .rdx) 240 x) :
    ∀ i < 16, ¬R (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) := fun i hi hr =>
  (hR _ hr).elim (regions_not_stack hpre ⟨_, ps_mem, inRange_add_self (by show 240 + i < 288; omega)⟩)
    (not_inRange_past (by omega) (by have := (region_ok hpre ps_mem).1; unfold NoWrap at this; omega))

/-- **Memory a call may change at the entry, or a block it may free, is none of `PoolReady`'s
bytes** (`PoolFoot`): a byte a dispatch reads is none of the runtime's at the entry, data memory
and in no line; a scratch cell's none of the runtime's, data memory and in no worker's lines
(`TlsScratch`). -/
theorem heap_not_pool (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) : ¬PoolFoot T pool wp cell sc x := by
  intro hf
  rcases hx with hx | hx
  swap
  · exact PoolFoot.not_regions hpre (freed_regions hx) hf
  have hmap := poolFoot_mapped hpre.2.2.2.1 hf
  have unm : ¬(m0.dmem.get? x).isNone := fun h => by rw [Option.isNone_iff_eq_none.mp h] at hmap; cases hmap
  rcases PoolFoot.reads (d := m0.dmem) hf with hD | ⟨i, hi, hc⟩
  · obtain ⟨-, hno, -, hnr⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 x hD
    rcases hx with h | h | ⟨j, hj, h⟩
    · exact hno h
    · exact unm h
    · exact hnr ⟨lineBlock (sc.lines j), List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨j, List.mem_range.mpr hj, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩), h⟩
  · have htls := hpre.2.2.2.1.2.2.2 i hi
    rcases hx with h | h | ⟨j, hj, h⟩
    · exact (htls.2.2.2 x hc).1 h
    · exact unm h
    · by_cases hij : i = j
      · subst hij
        exact (htls.2.2.2 x hc).2 h
      · exact htls.2.2.1 j hj hij x (.inl hc) (.inr h)

/-- **A block of the call's** (`CallBlk`) of positive size **is live**: a tree's layers' `Vec`'s
block, a layer's buffer (`LayerAt`), a clone's (`CloneOk`), a worker's current lines
(`TlsScratch`). -/
theorem CallBlk.live {σ : RtState} {g : Nat → BitVec 64} {d : MachineData} {taken : List (BitVec 64 × Nat)}
    (hly : ∀ t : Fin 3, ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g (120 + 3 * t.val)) (g (121 + 3 * t.val))
      (g (122 + 3 * t.val)) ls)
    (hcl : ∀ t : Fin 3, E.CloneOk σ0 m0 σ d (g (E.blkG t)) (a.leaves t).ones)
    (hpool : Products.PoolNow σ0 m0 σ T pool wp cell sc taken d.dmem) {b : BitVec 64 × Nat}
    (hb : CallBlk T sc a g d b) (hpos : 0 < b.2) : b ∈ σ.live := by
  rcases hb with ⟨t, rfl | ⟨j, hj, cap, q, h0, h8, rfl⟩ | ⟨hne, rfl⟩⟩ | ⟨i, hi, cap, q, h8, h16, hcap, rfl⟩
  · obtain ⟨ls, -, -, hlv, -⟩ := hly t
    exact hlv
  · obtain ⟨ls, hlen, -, -, -, hj'⟩ := hly t
    rw [hlen] at hj
    obtain ⟨cap', q', u0, u8, -, -, -, hblk⟩ := hj' j hj
    obtain rfl := UsizeAt.unique h0 u0
    obtain rfl : q = q' := BitVec.eq_of_toNat_eq (UsizeAt.unique h8 u8)
    rcases hblk with h0' | ⟨hlv, -⟩
    · subst h0'
      exact absurd hpos (by simp)
    · exact hlv
  · rcases hcl t with ⟨h1, -⟩ | ⟨-, hlv, -⟩
    · exact absurd h1 hne
    · exact hlv
  · obtain ⟨lines, hpr, -⟩ := hpool
    obtain ⟨⟨-, w8, w16, -⟩, hlv, -⟩ := hpr.2.2.2 i hi
    obtain rfl : cap = (lines i).2 := h8.2.symm.trans w8.2
    obtain rfl : q = (lines i).1 := BitVec.eq_of_toNat_eq (h16.2.symm.trans w16.2)
    exact hlv hcap

omit [Host] in
/-- **A byte of a block handed out during the call** (`Handed` since the entry, the call's blocks
given) is memory a call may change at the entry or in a block it may free, off the stack. -/
theorem handed_heap {σ : RtState}
    {d : MachineData} {p : BitVec 64} {n : Nat} (hh : Handed S σ0 σ (a.freed T sc) m0 d p n) {i : Nat} (hi : i < n) :
    (RtMem σ0 T sc.lines m0.dmem (p + BitVec.ofNat 64 i) ∨ InRegions (freedB a) (p + BitVec.ofNat 64 i)) ∧
      ¬scratchRet m0 S (p + BitVec.ofNat 64 i) := by
  obtain ⟨h1, -, h3⟩ := hh.2.2 i hi
  refine ⟨?_, h3⟩
  rcases h1 with h | h | ⟨r, hr, hxr⟩
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · simp only [List.mem_append] at hr
    rcases hr with (hr | hr) | hr
    · exact .inr ⟨r, List.mem_append_left _ hr, hxr⟩
    · exact .inr ⟨r, List.mem_append_right _ hr, hxr⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
      exact .inl (.inr (.inr ⟨j, List.mem_range.mp hj, hxr⟩))

/-- **A byte of the proof's block** (the entry's, or one handed out during the call, `PsAt`) is
memory a call may change at the entry or in a block it may free, off the stack. -/
theorem proof_heap (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {d : MachineData} {pv : TranscriptTier.VecHdr}
    (hprov : pv.block 1 = a.ps.proofBlock ∨ ∀ b ∈ pv.block 1, Handed S σ0 σ (a.freed T sc) m0 d b.1 b.2)
    {y : BitVec 64} (hy : InRegions (pv.block 1) y) :
    (RtMem σ0 T sc.lines m0.dmem y ∨ InRegions (freedB a) y) ∧ ¬scratchRet m0 S y := by
  obtain ⟨b, hb, hyb⟩ := hy
  rcases hprov with he | hh
  · have hy' : InRegions (freedB a) y := ⟨b, List.mem_append_right _ (he ▸ hb), hyb⟩
    exact ⟨.inr hy', regions_not_stack hpre (freed_regions hy')⟩
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hyb
  exact handed_heap (hh b hb) hi

omit [Host] in
/-- **A byte of the proof's block**, as the proof's header at `240(ps)` in `d` names it. -/
def ProofBlk (m0 d : MachineData) (y : BitVec 64) : Prop :=
  ∃ h : TranscriptTier.VecHdr, WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240) 8 h.cap.toNat ∧
    WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240 + 8#64) 8 h.ptr.toNat ∧ InRegions (h.block 1) y

omit [Host] in
/-- A byte of the proof's block (`ProofBlk`) is in the block of the header there. -/
theorem ProofBlk.block {d : MachineData} {y : BitVec 64} (h : ProofBlk m0 d y) {pv : TranscriptTier.VecHdr}
    {len : Nat} (hv : TranscriptTier.VecHdrAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240) pv len) :
    InRegions (pv.block 1) y := by
  obtain ⟨hv', w0, w8, hy⟩ := h
  have hcap : hv'.cap = pv.cap := BitVec.eq_of_toNat_eq (w0.2.symm.trans hv.1.2)
  have hptr : hv'.ptr = pv.ptr := BitVec.eq_of_toNat_eq (w8.2.symm.trans hv.2.1.2)
  have e : hv'.block 1 = pv.block 1 := by unfold TranscriptTier.VecHdr.block; rw [hcap, hptr]
  rwa [e] at hy

/-- **`PR` across writes to the stack, to arguments' bytes in no block the call may free, to the
proof's block** (`ProofBlk`) **and to the blocks `bs`** (live, handed out during the call, none of
the call's, as `hbs` says at `PR`'s runtime state), under ghosts `g'` that keep `PR`'s: `Base`, the
run (`Rest`) and the `ProverState` after the writes given. Every other byte `PR` reads is memory a
call may change at the entry (`regions_not_rtMem`), a `Leaves`' block's, a GOT slot's or one
`PoolReady` reads (`PoolFoot.not_regions`), or in a block of the call's (`CallBlk`), live, apart from
the proof's (`ProofApart`) and from `bs`' (`LiveDisjoint`). -/
theorem PR.frameB (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {k k' : Script (List E × List E)} {sp sp' : Sponge} {bytes bytes' : List UInt8} {held held' : Sponge}
    {g g' : Nat → BitVec 64} {d d' : MachineData} {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {L : Option Nat} (h : PR rt S σ0 m0 T pool wp cell dtpoff sc a k sp bytes held g d X L)
    (hb : Base m0 g' d') (hg : ∀ j, (j = 26 ∨ j = taskG ∨ (∃ t, j = E.blkG t) ∨ (120 ≤ j ∧ j < 129) ∨ (420 ≤ j ∧ j < 427)) → g' j = g j)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    {bs : List (BitVec 64 × Nat)}
    (hR : ∀ x, R x → scratchRet m0 S x ∨ (InRegions (a.regions m0) x ∧ ¬InRegions (freedB a) x) ∨ ProofBlk m0 d x ∨
      InRegions bs x)
    (hbs : ∀ σ, X σ g d → ∀ c ∈ bs, c ∈ σ.live ∧ Handed S σ0 σ (a.freed T sc) m0 d c.1 c.2 ∧
      ∀ b, CallBlk T sc a g d b → b ∈ σ.live → b ≠ c)
    (hhdr : ∀ i < 16, ¬R (reg m0 .rdx + BitVec.ofNat 64 (240 + i))) (hrest : Rest a k' sp' bytes')
    (hps : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ d → X σ g d →
      PsAt S σ0 m0 T sc a σ (reg m0 .rdx) held bytes d → PsAt S σ0 m0 T sc a σ (reg m0 .rdx) held' bytes' d')
    (hX : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ d → (∀ b, CallBlk T sc a g' d' b → CallBlk T sc a g d b) →
      X σ g d → X σ g' d' := by intros; trivial) :
    PR rt S σ0 m0 T pool wp cell dtpoff sc a k' sp' bytes' held' g' d' X L := by
  obtain ⟨σ, hrt, hlive, hpool, hcl, hpsAt, hly, hx⟩ := h.rt
  obtain ⟨pv, hP, hprov, -⟩ := id hpsAt
  have hpf := hP.2.1
  have hla : LiveApart σ d.dmem := hrt.2.1.1
  have hbs' := hbs σ hx
  /- the written blocks: the proof's and `bs`, live, of heap bytes -/
  let W := pv.block 1 ++ bs
  have hWl : ∀ c ∈ W, c ∈ σ.live := fun c hc => (List.mem_append.mp hc).elim (fun h => (hpf.2.1 c h).1)
    fun h => (hbs' c h).1
  have hWh : ∀ y, InRegions W y → RtMem σ0 T sc.lines m0.dmem y ∨ InRegions (freedB a) y := fun y ⟨c, hc, hy⟩ =>
    (List.mem_append.mp hc).elim (fun h => (proof_heap hpre hprov ⟨c, h, hy⟩).1) fun h => by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hy
      exact (handed_heap (hbs' c h).2.1 hi).1
  have hpb : ∀ x, R x → InRegions W x ∨ scratchRet m0 S x ∨
      (InRegions (a.regions m0) x ∧ ¬InRegions (freedB a) x) := fun x hx => by
    rcases hR x hx with h | h | h | ⟨c, hc, hxc⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · obtain ⟨c, hc, hxc⟩ := h.block hpf.1
      exact .inl ⟨c, List.mem_append_left _ hc, hxc⟩
    · exact .inl ⟨c, List.mem_append_right _ hc, hxc⟩
  /- a byte of the heap of a call, written: a written block's -/
  have hH : ∀ y, R y → (RtMem σ0 T sc.lines m0.dmem y ∨ InRegions (freedB a) y) → InRegions W y :=
    fun y hr hy => by
      rcases hpb y hr with h | h | h
      · exact h
      · exact absurd h (rtMemT_not_stack hpre hy)
      · exact absurd hy fun hy => hy.elim (regions_not_rtMem hpre h.1) h.2
  /- a live block of the call's: apart from the written ones -/
  have hcb : ∀ b, CallBlk T sc a g d b → b ∈ σ.live → ∀ y, InRange b.1 b.2 y → ¬InRegions W y :=
    fun b hb hl y hy ⟨c0, hc0, hyc⟩ => by
      rcases List.mem_append.mp hc0 with hc0 | hc0
      · exact not_both (hpf.2.1 c0 hc0).2.2 (hla.2.2 b hl).2.1
          (ProofApart.apart h.proofApart hla hpf.1 hpf.2.1 hb hl c0 hc0) hyc hy
      · have hne := (hbs' c0 hc0).2.2 b hb hl
        have : Std.Symm fun b b' : BitVec 64 × Nat => Apart b.1 b.2 b'.1 b'.2 :=
          ⟨fun _ _ h => ProverAsm.Transcript.X64Tier.Apart.symm h⟩
        exact not_both (hla.2.2 c0 (hWl c0 (List.mem_append_right _ hc0))).2.1 (hla.2.2 b hl).2.1
          (hla.2.1.forall (hWl c0 (List.mem_append_right _ hc0)) hl fun e => hne e.symm) hyc hy
  have hpool' : ∀ q, R q → ¬PoolFoot T pool wp cell sc q := fun q hr hf => by
    rcases hpb q hr with h | h | h
    · exact heap_not_pool hpre (hWh q h) hf
    · exact PoolFoot.not_stack hpre h hf
    · exact PoolFoot.not_regions hpre h.1 hf
  have hrt' : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d' := by
    refine hrt.frame hs hk (fun x hx ho => ?_) fun l hl i hi hr => ?_
    · obtain ⟨c0, hc0, hxc⟩ := hH x hx (hrt.2.2 x ho)
      obtain ⟨j, hj, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hxc
      exact hla.1 c0 (hWl c0 hc0) j hj ho
    · rcases hpb _ hr with ⟨c0, hc0, hxc⟩ | h | h
      · exact hrt.2.1.2.2.1 c0 (hWl c0 hc0) l hl i hi hxc
      · exact (pre_rt hpre).2.2.2.2.2 l hl i hi h
      · obtain ⟨r, hr, hxr⟩ := h.1
        exact (region_ok hpre hr).2 l hl i hi hxr
  have hgk : ∀ j, ((∃ t, j = E.blkG t) ∨ (120 ≤ j ∧ j < 129)) → g' j = g j :=
    fun j hj => hg j (hj.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr (.inl h))))
  have hlay : ∀ t : Fin 3, ∀ j < (g (122 + 3 * t.val)).toNat, ∀ i < 16,
      ¬R (off (g (121 + 3 * t.val)) (24 * j) + BitVec.ofNat 64 i) := fun t j hj i hi hr => by
    obtain ⟨ls, ⟨hl, hc, hlv, hnew, -⟩, -⟩ := hly t
    have hi' : 24 * j + i < 24 * (g (120 + 3 * t.val)).toNat := by omega
    rw [off, addr_add] at hr
    exact hcb _ (.inl ⟨t, .inl rfl⟩) hlv _ (inRange_add_self hi')
      (hH _ hr ((hnew.2.2 _ hi').1.imp_right taken_freed))
  have hcell : ∀ i < T, ∀ o, 8 ≤ o → o < 24 → ¬R (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o) :=
    fun i hi o _ ho hr => hpool' _ hr (.inr (.inr (.inr (.inr ⟨i, hi, inRange_add_self (Nat.lt_of_lt_of_le ho
      (by decide))⟩))))
  refine ⟨hb, by rw [hg 26 (.inl rfl)]; exact h.D, h.D64, by rw [hg taskG (.inr (.inl rfl))]; exact h.task,
    h.ones.keep fun j h1 h2 => hg j (.inr (.inr (.inr (.inr ⟨h1, h2⟩)))), hrest,
    h.proofApart.frame hgk hs hhdr hlay hcell, h.callApart.frame hgk hs hlay hcell, σ, hrt', hlive,
    PoolNow.keep hpool hk hs hpool', fun t => ?_, hps σ hrt hx hpsAt, fun t => ?_,
    hX σ hrt (fun _ => CallBlk.frame hgk hs hlay hcell) hx⟩
  · rw [hg _ (.inr (.inr (.inl ⟨t, rfl⟩)))]
    refine (hcl t).keepF hk hs (fun hne hl i hi hr => ?_) (fun _ h => h) hrt'.2.1.1.1
    rcases hcl t with h0 | ⟨-, -, ⟨hmp, -, hbn⟩, -⟩
    · exact hne h0.1
    rcases hpb _ hr with h | h | h
    · exact hcb _ (.inl ⟨t, .inr (.inr ⟨hne, rfl⟩)⟩) hl _ (inRange_add_self hi) h
    · exact new_not_stack hpre (hbn i hi).1 h
    · exact regions_not_rtMem hpre h.1 ((hbn i hi).1.elim .inl fun u => .inr (.inl u))
  · have ht := t.isLt
    rw [hg _ (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))),
      hg (121 + 3 * t.val) (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))),
      hg (122 + 3 * t.val) (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩))))]
    obtain ⟨ls, hl, hof⟩ := hly t
    refine ⟨ls, LayersAt.keepF hl hs hk fun b hb hlv i hi hr => ?_, hof⟩
    exact hcb b (.inl ⟨t, hb.imp_right .inl⟩) hlv _ (inRange_add_self hi) (hH _ hr (LayersAt.blk hl hb hi).1)

/-- **`PR` across writes to the stack, to arguments' bytes in no block the call may free, and to
the proof's block** (`ProofBlk`): `PR.frameB` with no other block. -/
theorem PR.frameP (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {k k' : Script (List E × List E)} {sp sp' : Sponge} {bytes bytes' : List UInt8} {held held' : Sponge}
    {g g' : Nat → BitVec 64} {d d' : MachineData} {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {L : Option Nat} (h : PR rt S σ0 m0 T pool wp cell dtpoff sc a k sp bytes held g d X L)
    (hb : Base m0 g' d') (hg : ∀ j, (j = 26 ∨ j = taskG ∨ (∃ t, j = E.blkG t) ∨ (120 ≤ j ∧ j < 129) ∨ (420 ≤ j ∧ j < 427)) → g' j = g j)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, R x → scratchRet m0 S x ∨ (InRegions (a.regions m0) x ∧ ¬InRegions (freedB a) x) ∨ ProofBlk m0 d x)
    (hhdr : ∀ i < 16, ¬R (reg m0 .rdx + BitVec.ofNat 64 (240 + i))) (hrest : Rest a k' sp' bytes')
    (hps : ∀ σ, PsAt S σ0 m0 T sc a σ (reg m0 .rdx) held bytes d → PsAt S σ0 m0 T sc a σ (reg m0 .rdx) held' bytes' d')
    (hX : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ d → (∀ b, CallBlk T sc a g' d' b → CallBlk T sc a g d b) →
      X σ g d → X σ g' d' := by intros; trivial) :
    PR rt S σ0 m0 T pool wp cell dtpoff sc a k' sp' bytes' held' g' d' X L :=
  h.frameB hpre hb hg hs hk (bs := []) (fun x hx => (hR x hx).imp_right (Or.imp_right .inl))
    (fun _ _ _ hc => absurd hc List.not_mem_nil) hhdr hrest (fun σ _ _ => hps σ) hX

/-- **`PR` across writes to the stack and to arguments' bytes** in no block the call may free
(`freedB`): `PR.frameP`. -/
theorem PR.frame (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {k k' : Script (List E × List E)} {sp sp' : Sponge} {bytes bytes' : List UInt8} {held held' : Sponge}
    {g g' : Nat → BitVec 64} {d d' : MachineData} {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {L : Option Nat} (h : PR rt S σ0 m0 T pool wp cell dtpoff sc a k sp bytes held g d X L)
    (hb : Base m0 g' d') (hg : ∀ j, (j = 26 ∨ j = taskG ∨ (∃ t, j = E.blkG t) ∨ (120 ≤ j ∧ j < 129) ∨ (420 ≤ j ∧ j < 427)) → g' j = g j)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, R x → scratchRet m0 S x ∨ InRegions (a.regions m0) x ∧ ¬InRegions (freedB a) x)
    (hhdr : ∀ i < 16, ¬R (reg m0 .rdx + BitVec.ofNat 64 (240 + i))) (hrest : Rest a k' sp' bytes')
    (hps : ∀ σ, PsAt S σ0 m0 T sc a σ (reg m0 .rdx) held bytes d → PsAt S σ0 m0 T sc a σ (reg m0 .rdx) held' bytes' d')
    (hX : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ d → (∀ b, CallBlk T sc a g' d' b → CallBlk T sc a g d b) →
      X σ g d → X σ g' d' := by intros; trivial) :
    PR rt S σ0 m0 T pool wp cell dtpoff sc a k' sp' bytes' held' g' d' X L :=
  h.frameP hpre hb hg hs hk (fun x hx => (hR x hx).imp_right .inl) hhdr hrest hps hX

/-- **`PR` across writes to the stack**, under ghosts `g'` that keep `PR`'s: `Base` given. -/
theorem PR.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {k : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge} {g g' : Nat → BitVec 64}
    {d d' : MachineData} {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {L : Option Nat} (h : PR rt S σ0 m0 T pool wp cell dtpoff sc a k sp bytes held g d X L)
    (hb : Base m0 g' d') (hg : ∀ j, (j = 26 ∨ j = taskG ∨ (∃ t, j = E.blkG t) ∨ (120 ≤ j ∧ j < 129) ∨ (420 ≤ j ∧ j < 427)) → g' j = g j)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, R x → scratchRet m0 S x)
    (hX : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ d → (∀ b, CallBlk T sc a g' d' b → CallBlk T sc a g d b) →
      X σ g d → X σ g' d' := by intros; trivial) :
    PR rt S σ0 m0 T pool wp cell dtpoff sc a k sp bytes held g' d' X L :=
  h.frame hpre hb hg hs hk (fun x hr => .inl (hR x hr)) (psHdr_not hpre fun x hr => .inl (hR x hr)) h.rest
    (fun _ hps => PsAt.stack hpre hps hs hk hR) hX

/-- **`PR` with fewer stored layers' contents** (`LayersUpTo L` to `LayersUpTo L'`). -/
theorem PR.relax {k : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {g : Nat → BitVec 64} {d : MachineData} {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {L L' : Option Nat} (h : PR rt S σ0 m0 T pool wp cell dtpoff sc a k sp bytes held g d X L)
    (hL : ∀ t ls, LayersUpTo L a.D (a.P t) ls → LayersUpTo L' a.D (a.P t) ls) :
    PR rt S σ0 m0 T pool wp cell dtpoff sc a k sp bytes held g d X L' := by
  obtain ⟨σ, h1, h2, h3, h4, h5, h6, hx⟩ := h.rt
  exact ⟨h.base, h.D, h.D64, h.task, h.ones, h.rest, h.proofApart, h.callApart, σ, h1, h2, h3, h4, h5,
    fun t => (h6 t).imp fun ls h => ⟨h.1, hL t ls h.2⟩, hx⟩

/-- **`PR` with the layers stored below `L`** from `PR` with all of them. -/
theorem PR.below {k : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {g : Nat → BitVec 64} {d : MachineData} {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    (h : PR rt S σ0 m0 T pool wp cell dtpoff sc a k sp bytes held g d X) (L : Nat) :
    PR rt S σ0 m0 T pool wp cell dtpoff sc a k sp bytes held g d X (some L) :=
  h.relax fun _ _ h => LayersOf.below h L

end

end

end ProverAsm.Bus.X64.Products.R
