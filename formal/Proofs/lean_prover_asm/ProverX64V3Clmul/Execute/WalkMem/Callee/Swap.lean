module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Bridge
public import ProverX64V3Clmul.Hints.Dlog.Ends
public import ProverX64V3Clmul.Hints.LogMiss.Keep

/-!
# A call that swaps some of the `Mem`'s blocks (x86-64)

`Mem::grow`, `RawVec<u32>::grow_one` on the unwritten reads and `Index::insert` on the g-power
table's index each change a part of the `Mem`'s 768 bytes and replace some of its blocks. This
module turns what their contracts give into a call on the `Mem` (`MemCallPost`), with
`bounded_dlog`'s table untouched:

- `MemCallPre0`: a call on the `Mem` (`MemCallPre`) without `MemFullAt.linksLt`, the bound of each
  link by `used`. `Mem::link` calls `Mem::grow` with a link to the cell it grows to already pushed,
  where that bound fails;
- `SwapRun`: the call's run: the `Mem`'s bytes `Wm` and the blocks `old` written, `old` swapped for
  `new`, the other blocks `keep`;
- `SwapRun.same`, `.keep_agree`, `.struct_agree`, `.empty_agree`: the bytes the call kept;
- `MemCallPost.of_swap`: the call on the `Mem`, given the new `Mem` in memory (`MemFullAt`);
- `MemFull0.regrow`: that `MemFullAt`, for a new page table, new pages and new unwritten reads.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Swap

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome not_inRange_of_apart')

open ProverX64V3Clmul.Execute.WalkMem.E2.Callee

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange AgreeAt.get inRange_of_off
  not_both_off)

open ProverX64V3Clmul.Execute.SegRun (MemAt PagesAt linkBucket pageCells)

open ProverAsm.Model.Execute (Mem)

open ProverAsm.Model.Hints (GPow babyTable)

@[expose] public section

/-- **`MemFullAt` but `linksLt`**: the `Mem` `x` at `a` in the headers `h`, no bound on its links. -/
structure MemFull0 (d : DataMem) (a : BitVec 64) (h : MemHdrs) (x : Mem GPow) : Prop where
  mem : MemAt d a h.pt h.pg h.ctrl h.t x
  gpow : GPowAt d (a + 48#64) h.gh x.g
  inv : x.g.Inv
  reads : MemReadsAt d (a + 24#64) h.rd x.unwrittenReads
  fresh : ∀ c, pageCells * x.pages ≤ c → x.cells c = ProverAsm.Model.Execute.Cell.unwritten
  linksGen : SegWalk.GenTableAt 32 ProverAsm.Runtime.HashTable.enc32
    ProverAsm.Runtime.HashTable.foldHash32 UInt32.toNat d (a + 696#64) h.ctrl h.t
  ptCap : 8 * h.pt.cap.toNat < 2 ^ 63
  linkVecs : ∃ lvh : Nat → VecHdr, h.lv = linkBlocks h.t lvh ∧
    ∀ i ≤ h.t.mask, (h.t.ctrl i).toNat < 0x80 →
      VecHdrAt d (linkBucket h.ctrl i + 8#64) (lvh i) (h.t.val i).length ∧
        4 * (lvh i).cap.toNat < 2 ^ 63
  ptForm : h.pt.ptr ≠ 0 ∧ h.pt.ptr.toNat % 8 = 0

/-- **A call on the `Mem` `x` at `ma`, its links not bounded by `used`**: what `MemCallPost.of_swap`
needs of `MemCallPre` and `MemHeld`, whose fields these are, with `MemFull0` for `MemFullAt`. -/
structure MemCallPre0 [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (ma : BitVec 64)
    (hm : MemHdrs) (x : Mem GPow) (tb : Option GPowHdr) (m : MachineData) : Prop where
  full : MemFull0 m.dmem ma hm x
  rt : RtPre rt S σ m
  df : m.df = false
  consts : HintsConsts σ m S
  vtable : VtableAt m.dmem ∧ VtableOffStack σ m S
  tableOff : TableOffStack m S ∧ TableBlocksOffStack tb m S
  stack : ∀ r ∈ memRegions ma hm x, Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 S) (S + 8)
  emptyStack : hm.t.mask = 0 → Apart hm.ctrl 16 (rspOf m - BitVec.ofNat 64 S) (S + 8)
  mapped : Mapped m.dmem ma memBytes
  live : BlocksLive σ m.dmem (hm.blocks x)
  table : DlogTableAt σ m.dmem tb
  disj : Disjoint (memRegions ma hm x)
  notOwned : NotOwned σ (memRegions ma hm x)
  got : ∀ r ∈ memRegions ma hm x, GotApart r.1 r.2
  offTable : OffTable tb (memRegions ma hm x)
  constsOff : ConstsOff (memRegions ma hm x)
  vtableOff : ∀ r ∈ memRegions ma hm x, Apart (addrOf vtableLabel + 32#64) 8 r.1 r.2
  pos : ∀ b ∈ hm.blocks x, 0 < b.2
  liveOff : ∀ b ∈ σ.live, ∀ p, InRange b.1 b.2 p → ¬ InRange ma memBytes p
  empty : EmptyGroupOk σ m.dmem ma (memRegions ma hm x) ∧
    (hm.t.mask = 0 → OffTable tb [(hm.ctrl, 16)])

/-- **A run that swapped the `Mem`'s blocks `old` for `new`**, from `m` to `m'` with `n` bytes of
stack, the runtime from `σ` to `σ'`: memory written in the `Mem`'s bytes `Wm`, off its program and
conflict site and none the runtime's after, and in `old`; `keep` the `Mem`'s other blocks; each
byte of `new` was the runtime's, unmapped or in `old`. -/
structure SwapRun [Kraken.Labels] (rt : Runtime) (n : Nat) (σ σ' : RtState) (ma : BitVec 64)
    (hm : MemHdrs) (x : Mem GPow) (Wm : BitVec 64 → Prop) (old new keep : List Region)
    (m m' : MachineData) : Prop where
  df : m'.df = false
  rt : RtPostRel rt n σ σ' (fun p ↦ Wm p ∨ InRegions old p) (InRegions old) m m'
  wm : ∀ p, Wm p → InRange ma memBytes p
  site : ∀ i, (728 ≤ i ∧ i < 736) ∨ (744 ≤ i ∧ i < 760) ∨ (764 ≤ i ∧ i < 768) →
    ¬ Wm (ma + BitVec.ofNat 64 i)
  wmOwn : ∀ p, Wm p → ¬ σ'.own p
  perm : (hm.blocks x).Perm (old ++ keep)
  swap : LiveSwap σ σ' old new
  src : ∀ p, InRegions new p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions old p
  pos : ∀ b ∈ new, 0 < b.2
  apart : new.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2

end

public section

/-! ## Without the links' bound -/

theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemFullAt.full0 {d : DataMem} {a : BitVec 64}
    {h : MemHdrs} {x : Mem GPow} (H : MemFullAt d a h x) : MemFull0 d a h x :=
  ⟨H.mem, H.gpow, H.inv, H.reads, H.fresh, H.linksGen, H.ptCap, H.linkVecs, H.ptForm⟩

/-- `MemFullAt` from `MemFull0` and the links' bound. -/
theorem MemFull0.full {d : DataMem} {a : BitVec 64} {h : MemHdrs} {x : Mem GPow}
    (H : MemFull0 d a h x) (hlt : ∀ c, ∀ p ∈ x.links c, p < x.used) : MemFullAt d a h x :=
  ⟨H.mem, H.gpow, H.inv, H.reads, H.fresh, hlt, H.linksGen, H.ptCap, H.linkVecs, H.ptForm⟩

section

variable [Kraken.Labels] {rt : Runtime} {n : Nat} {σ σ' : RtState} {ma : BitVec 64}
  {hm hm' : MemHdrs} {x x' : Mem GPow} {tb : Option GPowHdr} {Wm : BitVec 64 → Prop}
  {old new keep : List Region} {m m' : MachineData}

theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemCallPre.pre0
    (P : MemCallPre rt n σ ma hm x tb m) : MemCallPre0 rt n σ ma hm x tb m where
  full := P.held.full.full0
  rt := P.rt
  df := P.df
  consts := P.consts
  vtable := P.vtable
  tableOff := P.tableOff
  stack := P.stack
  emptyStack := P.emptyStack
  mapped := P.held.mapped
  live := P.held.live
  table := P.held.table
  disj := P.held.disj
  notOwned := P.held.notOwned
  got := P.held.got
  offTable := P.held.offTable
  constsOff := P.held.consts
  vtableOff := P.held.vtable
  pos := P.held.pos
  liveOff := P.held.liveOff
  empty := P.held.empty

namespace MemCallPre0

variable (P : MemCallPre0 rt n σ ma hm x tb m)

include P

theorem noWrap : NoWrap ma memBytes := P.disj.1 _ List.mem_cons_self

theorem stack_noWrap : NoWrap (rspOf m - BitVec.ofNat 64 n) (n + 8) := Calib.frame_noWrap P.rt.1

/-- **The links' static empty group**, where their table is empty. -/
theorem emptyGroup (h0 : hm.t.mask = 0) :
    NoWrap hm.ctrl 16 ∧ BytesAt m.dmem hm.ctrl (List.replicate 16 0xFF) ∧
      NotOwned σ [(hm.ctrl, 16)] ∧ (GotApart hm.ctrl 16 ∧ hm.ctrl = addrOf SegRun.Args.emptyGroupLabel) ∧
      ∀ r ∈ memRegions ma hm x, Apart hm.ctrl 16 r.1 r.2 := by
  have hl := P.full.mem.links.hdr
  have hw2 := hl.mask
  rw [show ma + 696#64 + 8#64 = ma + 704#64 by rw [BitVec.add_assoc]; rfl, h0] at hw2
  exact P.empty.1 hm.ctrl hl.ptr hw2

/-- **A byte of `TABLE`'s memory**: not the runtime's, off the call's stack, mapped. -/
theorem table_ok {p : BitVec 64} (hp : TableMem tb p) :
    ¬ σ.own p ∧ ¬ scratchRet m n p ∧ (m.dmem.get? p).isSome := by
  have ht := P.table
  rcases hp with hp | ⟨g, hg, b, hb, hpb⟩
  · exact ⟨ht.2.2.1 p ⟨_, List.mem_singleton_self _, hp⟩,
      not_in_of_apart ht.2.1 P.stack_noWrap P.tableOff.1 hp, isSome_of_mapped' ht.1 hp⟩
  · obtain ⟨hl, hbm, hbnw⟩ := (LogMissProof.DlogTableAt.built ht hg).2.2.1 b hb
    refine ⟨fun ho ↦ P.rt.2.2.1.1 b hl _ hpb (by rwa [add_sub_toNat']),
      not_in_of_apart hbnw P.stack_noWrap (P.tableOff.2 g hg b hb) hpb, isSome_of_mapped' hbm hpb⟩

/-- **A byte of the `Mem`'s regions**: not the runtime's, off the call's stack, mapped. -/
theorem region_ok {r : Region} (hr : r ∈ memRegions ma hm x) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : ¬ σ.own p ∧ ¬ scratchRet m n p ∧ (m.dmem.get? p).isSome := by
  refine ⟨P.notOwned p ⟨r, hr, hp⟩, not_in_of_apart (P.disj.1 r hr) P.stack_noWrap (P.stack r hr) hp,
    ?_⟩
  rcases List.mem_cons.mp hr with rfl | hr'
  · exact isSome_of_mapped' P.mapped hp
  · exact isSome_of_mapped' (P.live r hr').2.1 hp

/-- A byte of the links' static empty group: not the runtime's, off the call's stack, mapped. -/
theorem empty_ok (h0 : hm.t.mask = 0) {p : BitVec 64} (hp : InRange hm.ctrl 16 p) :
    ¬ σ.own p ∧ ¬ scratchRet m n p ∧ (m.dmem.get? p).isSome := by
  obtain ⟨hnw, hby, hno, -, -⟩ := P.emptyGroup h0
  refine ⟨hno p ⟨_, List.mem_singleton_self _, hp⟩,
    not_in_of_apart hnw P.stack_noWrap (P.emptyStack h0) hp, ?_⟩
  have := hby (p - hm.ctrl).toNat (by simpa [InRange] using hp)
  rw [add_sub_toNat'] at this
  rw [this]
  rfl

/-- A byte of the `Mem`'s regions is not `TABLE`'s memory. -/
theorem region_offTable {r : Region} (hr : r ∈ memRegions ma hm x) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : ¬ TableMem tb p := by
  have hnw := P.disj.1 r hr
  obtain ⟨hT, hB⟩ := P.offTable r hr
  rintro (hpT | ⟨g, hg, b, hb, hpb⟩)
  · exact not_in_of_apart hnw P.table.2.1 hT hp hpT
  · exact not_in_of_apart hnw ((LogMissProof.DlogTableAt.built P.table hg).2.2.1 b hb).2.2
      (hB g hg b hb) hp hpb

end MemCallPre0

namespace SwapRun

variable (R : SwapRun rt n σ σ' ma hm x Wm old new keep m m')

include R

theorem old_mem {r : Region} (hr : r ∈ old) : r ∈ memRegions ma hm x :=
  List.mem_cons_of_mem _ (R.perm.mem_iff.2 (List.mem_append_left _ hr))

/-- The `Mem`'s bytes and the blocks the call kept are regions of the `Mem`. -/
theorem keep_mem {r : Region} (hr : r ∈ (ma, memBytes) :: keep) : r ∈ memRegions ma hm x := by
  rcases List.mem_cons.1 hr with rfl | hr
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (R.perm.mem_iff.2 (List.mem_append_right _ hr))

variable (P : MemCallPre0 rt n σ ma hm x tb m)

include P

/-- The `Mem`'s regions, the swapped blocks before the others, pairwise apart. -/
theorem pairwise : ((ma, memBytes) :: (old ++ keep)).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 :=
  (List.Perm.cons _ R.perm).pairwise P.disj.2 fun hab ↦ apart_symm hab

/-- The swapped blocks are apart from the `Mem`'s bytes and its other blocks. -/
theorem old_keep {o r : Region} (ho : o ∈ old) (hr : r ∈ (ma, memBytes) :: keep) :
    Apart o.1 o.2 r.1 r.2 := by
  have h := List.pairwise_cons.1 (R.pairwise P)
  rcases List.mem_cons.1 hr with rfl | hr
  · exact apart_symm (h.1 o (List.mem_append_left _ ho))
  · exact (List.pairwise_append.1 h.2).2.2 o ho r hr

/-- A byte of the `Mem`'s bytes or of a block kept is none of the swapped blocks'. -/
theorem not_old {r : Region} (hr : r ∈ (ma, memBytes) :: keep) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : ¬ InRegions old p := fun ⟨o, ho, hpo⟩ ↦
  not_inRange_of_apart' (P.disj.1 o (R.old_mem ho)) (P.disj.1 r (R.keep_mem hr))
    (R.old_keep P ho hr) hpo hp

omit P in
/-- A byte that is not the runtime's, off the stack and mapped, and that the call did not write,
is kept. -/
theorem same {p : BitVec 64} (hok : ¬ σ.own p ∧ ¬ scratchRet m n p ∧ (m.dmem.get? p).isSome)
    (h1 : ¬ Wm p) (h2 : ¬ InRegions old p) : m'.dmem.get? p = m.dmem.get? p := by
  obtain ⟨ho, hs, hmap⟩ := hok
  refine R.rt.2.2.2.1 p fun hc ↦ ?_
  rcases hc with hc | hc | (hc | hc) | hc
  · exact ho hc
  · refine hs ?_
    unfold scratch scratchRet InRange at *
    omega
  · exact h1 hc
  · exact h2 hc
  · exact not_isNone_of_isSome hmap hc

/-- **A block kept keeps its bytes.** -/
theorem keep_agree {r : Region} (hr : r ∈ keep) : AgreeAt m.dmem m'.dmem r.1 r.2 :=
  AgreeAt.of_inRange fun p hp ↦
    have hr' := R.keep_mem (List.mem_cons_of_mem _ hr)
    R.same (P.region_ok hr' hp)
      (fun hw ↦ not_inRange_of_apart' P.noWrap (P.disj.1 r hr')
        ((List.pairwise_cons.1 (R.pairwise P)).1 r (List.mem_append_right _ hr)) (R.wm p hw) hp)
      (R.not_old P (List.mem_cons_of_mem _ hr) hp)

/-- A byte of the `Mem` that the call did not write is kept. -/
theorem struct_same {i : Nat} (hi : i < memBytes) (hw : ¬ Wm (ma + BitVec.ofNat 64 i)) :
    m'.dmem.get? (ma + BitVec.ofNat 64 i) = m.dmem.get? (ma + BitVec.ofNat 64 i) :=
  have hp : InRange ma memBytes (ma + BitVec.ofNat 64 i) := inRange_add_ofNat hi
  R.same (P.region_ok List.mem_cons_self hp) hw (R.not_old P List.mem_cons_self hp)

/-- **The `Mem`'s bytes `[o, o + k)` are kept** where the call wrote none of them. -/
theorem struct_agree {o k : Nat} (hk : o + k ≤ memBytes)
    (hw : ∀ i, o ≤ i → i < o + k → ¬ Wm (ma + BitVec.ofNat 64 i)) :
    AgreeAt m.dmem m'.dmem (ma + BitVec.ofNat 64 o) k := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact R.struct_same P (by omega) (hw _ (by omega) (by omega))

/-- The links' static empty group is kept. -/
theorem empty_agree (h0 : hm.t.mask = 0) : AgreeAt m.dmem m'.dmem hm.ctrl 16 :=
  AgreeAt.of_inRange fun p hp ↦ by
    obtain ⟨hnw, -, -, -, hap⟩ := P.emptyGroup h0
    exact R.same (P.empty_ok h0 hp)
      (fun hw ↦ not_inRange_of_apart' hnw P.noWrap (hap _ List.mem_cons_self) hp (R.wm p hw))
      fun ⟨o, ho, hpo⟩ ↦ not_inRange_of_apart' hnw (P.disj.1 o (R.old_mem ho))
        (hap o (R.old_mem ho)) hp hpo

/-- `TABLE`'s memory is kept, and is none of the swapped blocks'. -/
theorem table_same {p : BitVec 64} (hp : TableMem tb p) :
    m'.dmem.get? p = m.dmem.get? p ∧ ¬ InRegions old p := by
  have h2 : ¬ InRegions old p := fun ⟨o, ho, hpo⟩ ↦ P.region_offTable (R.old_mem ho) hpo hp
  exact ⟨R.same (P.table_ok hp) (fun hw ↦ P.region_offTable List.mem_cons_self (R.wm p hw) hp) h2,
    h2⟩

omit P in
/-- A byte that is not the runtime's nor in the swapped blocks, mapped, stays mapped. -/
theorem mapped_at {p : BitVec 64} (hok : ¬ σ.own p ∧ (m.dmem.get? p).isSome ∧ ¬ InRegions old p) :
    (m'.dmem.get? p).isSome := R.rt.1.2 p (fun h ↦ h.elim hok.1 hok.2.2) hok.2.1

omit P in
/-- A byte unmapped after the call was the runtime's, unmapped or in the swapped blocks. -/
theorem none_at {p : BitVec 64} (hn : (m'.dmem.get? p).isNone) :
    σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions old p := by
  refine Classical.byContradiction fun hc ↦ not_isNone_of_isSome (R.mapped_at ⟨fun h ↦ hc (.inl h), ?_,
    fun h ↦ hc (.inr (.inr h))⟩) hn
  cases hd : m.dmem.get? p with
  | none => exact absurd (.inr (.inl (by rw [hd]; rfl))) hc
  | some _ => rfl

omit P in
/-- **The runtime owns after the call** only what it owned, what was unmapped, the swapped blocks. -/
theorem own {p : BitVec 64} (ho : σ'.own p) :
    σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions old p := by
  rcases R.rt.2.2.2.2.1 p ho with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact absurd ho (R.wmOwn p h)
  · exact .inr (.inr h)

omit P in
theorem new_live {b : Region} (hb : b ∈ new) :
    b ∈ σ'.live ∧ Mapped m'.dmem b.1 b.2 ∧ NoWrap b.1 b.2 :=
  have hl := (R.swap b).2 (.inr hb)
  ⟨hl, (R.rt.2.2.1.2.2 b hl).1, (R.rt.2.2.1.2.2 b hl).2.1⟩

omit P in
/-- **A new block is apart from bytes it could not take**: mapped, none the runtime's, none of the
swapped blocks'. -/
theorem new_apart {b : Region} (hb : b ∈ new) {a : BitVec 64} {k : Nat} (ha : NoWrap a k)
    (hk : 0 < k) (hok : ∀ p, InRange a k p →
      ¬ σ.own p ∧ (m.dmem.get? p).isSome ∧ ¬ InRegions old p) : Apart b.1 b.2 a k :=
  apart_of_bytes (R.new_live hb).2.2 ha (R.pos b hb) hk fun p hp hpa ↦ by
    obtain ⟨h1, h2, h3⟩ := hok p hpa
    rcases R.src p ⟨b, hb, hp⟩ with h | h | h
    · exact h1 h
    · exact not_isNone_of_isSome h2 h
    · exact h3 h

/-- A new block is apart from the `Mem`'s bytes and from each block kept. -/
theorem new_keep {b r : Region} (hb : b ∈ new) (hr : r ∈ (ma, memBytes) :: keep) :
    Apart b.1 b.2 r.1 r.2 := by
  refine R.new_apart hb (P.disj.1 r (R.keep_mem hr)) ?_ fun p hp ↦
    have h := P.region_ok (R.keep_mem hr) hp
    ⟨h.1, h.2.2, R.not_old P hr hp⟩
  rcases List.mem_cons.1 hr with rfl | hr
  · show 0 < memBytes
    decide
  · exact P.pos r (R.perm.mem_iff.2 (List.mem_append_right _ hr))

/-- A block kept stays live. -/
theorem keep_live {b : Region} (hb : b ∈ keep) : b ∈ σ.live ∧ b ∉ old ∧ b ∈ σ'.live := by
  have hb' := R.perm.mem_iff.2 (List.mem_append_right old hb)
  have hl := (P.live b hb').1
  have ho : b ∉ old := fun ho ↦
    not_apart_self (P.pos b hb') (R.old_keep P ho (List.mem_cons_of_mem _ hb))
  exact ⟨hl, ho, (R.swap b).2 (.inl ⟨hl, ho⟩)⟩

/-- **A new block was handed out**, of the `Mem`'s old blocks among others. -/
theorem new_handed {b : Region} (hb : b ∈ new) :
    Handed n σ σ' (InRegions (hm.blocks x)) m m' b.1 b.2 := by
  obtain ⟨hl, hmap, hnw⟩ := R.new_live hb
  refine ⟨hmap, hnw, fun i hi ↦ ⟨?_, R.rt.2.2.1.1 b hl i hi, fun hs ↦ ?_⟩⟩
  · exact (R.src _ ⟨b, hb, inRange_add_ofNat hi⟩).imp_right (Or.imp_right fun ⟨o, ho, hp⟩ ↦
      ⟨o, R.perm.mem_iff.2 (List.mem_append_left _ ho), hp⟩)
  · rcases R.src _ ⟨b, hb, inRange_add_ofNat hi⟩ with h | h | ⟨o, ho, hp⟩
    · exact P.rt.2.2.2.1 _ hs h
    · exact not_isNone_of_isSome (isSome_of_mapped' P.rt.1.2.2 hs) h
    · exact (P.region_ok (R.old_mem ho) hp).2.1 hs

/-- **The new blocks are apart from the module's constants.** -/
theorem new_consts : ConstsOff new := fun r hr ↦ by
  have hc : ∀ p, ConstByte p → ¬ σ.own p ∧ (m.dmem.get? p).isSome ∧ ¬ InRegions old p :=
    fun p hp ↦ by
      have h := LogMissProof.HintsConsts.solid P.consts P.stack_noWrap hp
      exact ⟨h.1, h.2.1, fun ⟨o, ho, hpo⟩ ↦ LogMissProof.ConstsOff.not_in P.consts P.constsOff
        (R.old_mem ho) (P.disj.1 o (R.old_mem ho)) hp hpo⟩
  exact ⟨fun l hl ↦ apart_symm (R.new_apart hr (P.consts.1 l hl).2.2.1 (by decide)
      fun p hp ↦ hc p (.inl ⟨l, hl, hp⟩)),
    apart_symm (R.new_apart hr P.consts.2.2.1 (by decide) fun p hp ↦ hc p (.inr (.inl hp))),
    apart_symm (R.new_apart hr P.consts.2.1.2.1.2.1 (by decide) fun p hp ↦ hc p (.inr (.inr hp)))⟩

/-- The new blocks are apart from `TABLE` and its blocks. -/
theorem new_offTable : OffTable tb new := fun r hr ↦ by
  have hT : ∀ p, TableMem tb p → ¬ σ.own p ∧ (m.dmem.get? p).isSome ∧ ¬ InRegions old p :=
    fun p hp ↦ ⟨(P.table_ok hp).1, (P.table_ok hp).2.2, (R.table_same P hp).2⟩
  refine ⟨R.new_apart hr P.table.2.1 (by decide) fun p hp ↦ hT p (.inl hp), fun g hg b hb ↦ ?_⟩
  have hbt := LogMissProof.DlogTableAt.built P.table hg
  exact R.new_apart hr (hbt.2.2.1 b hb).2.2 (hbt.blocks_pos hb) fun p hp ↦
    hT p (.inr ⟨g, hg, b, hb, hp⟩)

/-- The new blocks are apart from the closure's vtable word. -/
theorem new_vtable {r : Region} (hr : r ∈ new) : Apart (addrOf vtableLabel + 32#64) 8 r.1 r.2 := by
  have hvt := P.vtable
  refine apart_symm (R.new_apart hr hvt.1.2 (by decide) fun p hp ↦ ⟨?_, ?_, fun ⟨o, ho, hpo⟩ ↦
    not_inRange_of_apart' hvt.1.2 (P.disj.1 o (R.old_mem ho)) (P.vtableOff o (R.old_mem ho)) hp hpo⟩)
  · have := hvt.2.2.2 _ hp
    rwa [add_sub_toNat'] at this
  · exact isSome_of_mapped' hvt.1.1.1 hp

/-- **`TABLE` is held as before**, with the runtime at `σ'`. -/
theorem table : DlogTableAt σ' m'.dmem tb := by
  refine DlogTableAt.of_rt (Hints.DlogTableAt.of_agree P.table fun p hp ↦
    (R.table_same P hp).1) (fun p hp ho ↦ ?_) fun g hg b hb ↦ (R.swap b).2 (.inl ⟨?_, fun ho ↦ ?_⟩)
  · obtain ⟨r, hr, hp⟩ := hp
    rw [List.mem_singleton] at hr
    subst hr
    have h := P.table_ok (.inl hp)
    rcases R.own ho with h' | h' | h'
    · exact h.1 h'
    · exact not_isNone_of_isSome h.2.2 h'
    · exact (R.table_same P (.inl hp)).2 h'
  · exact ((LogMissProof.DlogTableAt.built P.table hg).2.2.1 b hb).1
  · exact not_apart_self ((LogMissProof.DlogTableAt.built P.table hg).blocks_pos hb)
      ((P.offTable b (R.old_mem ho)).2 g hg b hb)

/-- **The `Mem` held after the swap**, in the headers `hm'` whose blocks are `new` and `keep`, the
links' table where it was. -/
theorem held (hfull : MemFullAt m'.dmem ma hm' x') (hperm : (hm'.blocks x').Perm (new ++ keep))
    (hctrl : hm'.ctrl = hm.ctrl) (hmask : hm'.t.mask = hm.t.mask) :
    MemHeld σ' m'.dmem ma hm' x' tb := by
  have hmem : ∀ {r}, r ∈ memRegions ma hm' x' → r ∈ (ma, memBytes) :: keep ∨ r ∈ new :=
    fun {r} hr ↦ by
      rcases List.mem_cons.1 hr with rfl | hr
      · exact .inl List.mem_cons_self
      · exact (List.mem_append.1 (hperm.mem_iff.1 hr)).symm.imp_left (List.mem_cons_of_mem _)
  have hblk : ∀ {b}, b ∈ hm'.blocks x' → b ∈ new ∨ b ∈ keep := fun hb ↦
    List.mem_append.1 (hperm.mem_iff.1 hb)
  have hkb : ∀ {b}, b ∈ keep → b ∈ hm.blocks x := fun hb ↦
    R.perm.mem_iff.2 (List.mem_append_right _ hb)
  -- A byte the runtime did not own, mapped and off the swapped blocks, is not its after.
  have hno : ∀ {p}, ¬ σ.own p → (m.dmem.get? p).isSome → ¬ InRegions old p → ¬ σ'.own p :=
    fun h1 h2 h3 ho ↦ by
      rcases R.own ho with h | h | h
      · exact h1 h
      · exact not_isNone_of_isSome h2 h
      · exact h3 h
  have hempty : hm.t.mask = 0 → NoWrap hm'.ctrl 16 ∧
      BytesAt m'.dmem hm'.ctrl (List.replicate 16 0xFF) ∧ NotOwned σ' [(hm'.ctrl, 16)] ∧
      (GotApart hm'.ctrl 16 ∧ hm'.ctrl = addrOf SegRun.Args.emptyGroupLabel) ∧
      ∀ r ∈ memRegions ma hm' x', Apart hm'.ctrl 16 r.1 r.2 := fun h0 ↦ by
    rw [hctrl]
    obtain ⟨hnw, hby, -, hgot, hap⟩ := P.emptyGroup h0
    have hok : ∀ p, InRange hm.ctrl 16 p →
        ¬ σ.own p ∧ (m.dmem.get? p).isSome ∧ ¬ InRegions old p := fun p hp ↦
      ⟨(P.empty_ok h0 hp).1, (P.empty_ok h0 hp).2.2, fun ⟨o, ho, hpo⟩ ↦
        not_inRange_of_apart' hnw (P.disj.1 o (R.old_mem ho)) (hap o (R.old_mem ho)) hp hpo⟩
    refine ⟨hnw, SegWalk.BytesAt.agree hby (R.empty_agree P h0), ?_, hgot, fun r hr ↦ ?_⟩
    · rintro p ⟨r, hr, hp⟩
      rw [List.mem_singleton] at hr
      subst hr
      exact hno (hok p hp).1 (hok p hp).2.1 (hok p hp).2.2
    · rcases hmem hr with hr | hr
      · exact hap r (R.keep_mem hr)
      · exact apart_symm (R.new_apart hr hnw (by decide) hok)
  refine {
    full := hfull
    mapped := fun i hi ↦
      have hp := Hints.inRange_off0 (b := ma) hi
      R.mapped_at ⟨(P.region_ok List.mem_cons_self hp).1, P.mapped i hi, R.not_old P List.mem_cons_self hp⟩
    live := fun b hb ↦ ?_
    table := R.table P
    disj := ⟨fun r hr ↦ (hmem hr).elim (fun hr ↦ P.disj.1 r (R.keep_mem hr)) fun hr ↦
      (R.new_live hr).2.2, ?_⟩
    notOwned := fun p ⟨r, hr, hp⟩ ↦ ?_
    got := fun r hr ↦ (hmem hr).elim (fun hr ↦ P.got r (R.keep_mem hr)) fun hr ↦
      R.rt.2.2.2.2.2.1.2.1 r (R.new_live hr).1
    offTable := fun r hr ↦ (hmem hr).elim (fun hr ↦ P.offTable r (R.keep_mem hr))
      (R.new_offTable P r)
    consts := fun r hr ↦ (hmem hr).elim (fun hr ↦ P.constsOff r (R.keep_mem hr)) (R.new_consts P r)
    vtable := fun r hr ↦ (hmem hr).elim (fun hr ↦ P.vtableOff r (R.keep_mem hr)) (R.new_vtable P)
    pos := fun b hb ↦ (hblk hb).elim (R.pos b) fun hb ↦ P.pos b (hkb hb)
    liveOff := fun b hb p hpb hpm ↦ ?_
    empty := ⟨fun ctrl hc h0 ↦ ?_, fun h0 ↦ ?_⟩ }
  · rcases hblk hb with hb | hb
    · exact R.new_live hb
    · obtain ⟨-, hmap, hnw⟩ := P.live b (hkb hb)
      exact ⟨(R.keep_live P hb).2.2, fun i hi ↦
        have hp := Hints.inRange_off0 (b := b.1) hi
        R.mapped_at ⟨(P.region_ok (List.mem_cons_of_mem _ (hkb hb)) hp).1, hmap i hi,
          R.not_old P (List.mem_cons_of_mem _ hb) hp⟩, hnw⟩
  · refine (List.Perm.cons (ma, memBytes) hperm.symm).pairwise ?_ fun hab ↦ apart_symm hab
    have hk := List.pairwise_cons.1 (R.pairwise P)
    refine List.pairwise_cons.2 ⟨fun r hr ↦ ?_, List.pairwise_append.2 ⟨R.apart,
      (List.pairwise_append.1 hk.2).2.1, fun b hb r hr ↦
        R.new_keep P hb (List.mem_cons_of_mem _ hr)⟩⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact apart_symm (R.new_keep P hr List.mem_cons_self)
    · exact hk.1 r (List.mem_append_right _ hr)
  · rcases hmem hr with hr | hr
    · have h := P.region_ok (R.keep_mem hr) hp
      exact hno h.1 h.2.2 (R.not_old P hr hp)
    · intro ho
      exact R.rt.2.2.1.1 r (R.new_live hr).1 _ hp (by rwa [add_sub_toNat'])
  · rcases (R.swap b).1 hb with ⟨hl, -⟩ | hb
    · exact P.liveOff b hl p hpb hpm
    · exact not_inRange_of_apart' (R.new_live hb).2.2 P.noWrap (R.new_keep P hb List.mem_cons_self)
        hpb hpm
  · obtain ⟨hw1, hw2⟩ := links_words hfull
    have h0' : hm.t.mask = 0 := hmask ▸ wordAt_eq hw2 h0
    have hc' : ctrl = hm'.ctrl := (BitVec.eq_of_toNat_eq (wordAt_eq hw1 hc)).symm
    subst hc'
    exact hempty h0'
  · rw [hctrl]
    exact P.empty.2 (hmask ▸ h0)

end SwapRun

/-- **A call that swapped some of the `Mem`'s blocks is a call on the `Mem`**: from `MemCallPre0`,
the call's run (`SwapRun`) and the new `Mem` `x'` in memory in the headers `hm'`, whose blocks are
the new ones and those kept, the links' table where it was. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemCallPost.of_swap
    (P : MemCallPre0 rt n σ ma hm x tb m) (R : SwapRun rt n σ σ' ma hm x Wm old new keep m m')
    (hfull : MemFullAt m'.dmem ma hm' x') (hperm : (hm'.blocks x').Perm (new ++ keep))
    (hctrl : hm'.ctrl = hm.ctrl) (hmask : hm'.t.mask = hm.t.mask)
    {ret : MemHdrs → MachineData → Prop} (hret : ret hm' m') :
    MemCallPost rt n σ ma hm x tb x' (fun _ ↦ False) [] ret m m' := by
  refine ⟨R.df, σ', hm', tb, rtPost_mono R.rt (fun p hp ↦ .inl ?_) fun p ⟨o, h, hp⟩ ↦
      ⟨o, R.perm.mem_iff.2 (List.mem_append_left _ h), hp⟩,
    fun i hi ↦ R.struct_same P (by unfold memBytes; omega) (R.site i hi),
    fun p ho ↦ (R.own ho).imp_right (Or.imp_right fun ⟨o, h, hp⟩ ↦
      ⟨o, R.perm.mem_iff.2 (List.mem_append_left _ h), hp⟩),
    R.held P hfull hperm hctrl hmask, fun _ ↦ rfl, fun h ↦ ⟨hmask ▸ h, hctrl⟩, fun b ↦ ?_,
    fun b hb ↦ ?_, fun b hb ↦ ?_, hret⟩
  · rcases hp with hp | ⟨o, h, hp⟩
    · exact ⟨_, List.mem_cons_self, R.wm p hp⟩
    · exact ⟨o, R.old_mem h, hp⟩
  · rw [R.swap b, tableNew_self]
    simp only [List.append_nil, List.mem_append, hperm.mem_iff, R.perm.mem_iff]
    by_cases hk : b ∈ keep
    · obtain ⟨h1, h2, -⟩ := R.keep_live P hk
      simp only [h1, h2, hk, not_false_eq_true, and_self, true_or, or_true]
    · simp only [hk, or_false]
  · rw [List.append_nil] at hb
    rcases List.mem_append.1 (hperm.mem_iff.1 hb) with hb | hb
    · exact .inr (R.new_handed P hb)
    · exact .inl (R.perm.mem_iff.2 (List.mem_append_right _ hb))
  · rw [tableNew_self] at hb
    exact absurd hb List.not_mem_nil

end

/-! ## The new `Mem` in memory -/

/-- **The `Mem` with a new page table, new pages and new unwritten reads**: memory that agrees on
the `Mem`'s bytes off the page table's header (`0`–`24`), the reads' (`24`–`48`) and `used` (`736`),
on the links' and the g-power table's blocks and on the links' empty table's static group, and that
holds the page table `pt'` of `pages'` pages at `pg'`, `used'` and the reads in `rd'`. -/
theorem MemFull0.regrow {d d' : DataMem} {ma : BitVec 64} {hm : MemHdrs} {x : Mem GPow}
    (h : MemFull0 d ma hm x)
    (hE : hm.t.mask = 0 → BytesAt d hm.ctrl (List.replicate 16 0xFF))
    (hM : ∀ i < memBytes, 48 ≤ i → (i < 736 ∨ 744 ≤ i) →
      d'.get? (ma + BitVec.ofNat 64 i) = d.get? (ma + BitVec.ofNat 64 i))
    (hT : ∀ r ∈ ProverAsm.Runtime.HashTable.block 32 hm.ctrl hm.t.mask, AgreeAt d d' r.1 r.2)
    (hL : ∀ r ∈ hm.lv, AgreeAt d d' r.1 r.2) (hG : ∀ r ∈ hm.gh.blocks x.g, AgreeAt d d' r.1 r.2)
    (hS : hm.t.mask = 0 → AgreeAt d d' hm.ctrl 16)
    {pt' rd' : VecHdr} {pg' : Nat → BitVec 64} {pages' used' : Nat}
    (hp : PagesAt d' ma pt' pg' pages' x.cells) (hpl : x.pages ≤ pages')
    (hcap : 8 * pt'.cap.toNat < 2 ^ 63) (hform : pt'.ptr ≠ 0 ∧ pt'.ptr.toNat % 8 = 0) (hu : WordAt d' (ma + 736#64) 8 used')
    (hlt : ∀ c, ∀ p ∈ x.links c, p < used') (hul : used' ≤ pageCells * pages')
    (hr : MemReadsAt d' (ma + 24#64) rd' x.unwrittenReads) :
    MemFullAt d' ma { hm with pt := pt', pg := pg', rd := rd' }
      { x with pages := pages', used := used' } := by
  have agr : ∀ o k, 48 ≤ o → o + k ≤ memBytes → (o + k ≤ 736 ∨ 744 ≤ o) →
      AgreeAt d d' (ma + BitVec.ofNat 64 o) k := fun o k h1 h2 h3 i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hM (o + i) (by omega) (by omega) (by omega)
  obtain ⟨hl1, hl2, hl3⟩ := links_agree_of h.mem.links h.linksGen h.linkVecs hE
    (agr 696 32 (by decide) (by decide) (.inl (by decide)))
    (fun r hr ↦ by
      unfold ProverAsm.Runtime.HashTable.regions at hr
      split at hr
      · rename_i hm0; rw [List.mem_singleton] at hr; subst hr; exact hS hm0
      · exact hT r hr) hL
  exact ⟨⟨hp, hl1, hu, hul, SegWalk.wAgree0 h.mem.counts
      (agr 760 4 (by decide) (by decide) (.inr (by decide))) le_rfl⟩,
    GPowAt.of_agree h.gpow fun p hp ↦ hp.elim
      (fun hp ↦ (agr 48 gpowBytes (by decide) (by decide) (.inl (by decide))).get hp)
      fun ⟨r, hr, hp⟩ ↦ (hG r hr).get hp,
    h.inv, hr, fun c hc ↦ h.fresh c (le_trans (Nat.mul_le_mul_left _ hpl) hc), hlt, hl2, hcap, hl3, hform⟩

/-- A byte at offset `i` of the `Mem`'s is not one of its bytes `[o, o + k)`, `i` outside them. -/
theorem struct_not_in {ma : BitVec 64} (hnw : NoWrap ma memBytes) {i o k : Nat} (hi : i < memBytes)
    (hk : o + k ≤ memBytes) (h : i < o ∨ o + k ≤ i) :
    ¬ InRange (ma + BitVec.ofNat 64 o) k (ma + BitVec.ofNat 64 i) :=
  not_both_off (o := i) (k := 1) (o' := o) (k' := k) hnw (by omega) hk (by omega)
    (by simp [InRange])

end

end ProverX64V3Clmul.Execute.WalkMem.Swap
