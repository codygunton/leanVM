module

public import ProverX64V3Clmul.Runtime.Ghost.Fns
public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import ProverX64V3Clmul.Execute.SegWalk.Room
public import ProverX64V3Clmul.Execute.SegWalk.Handler
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.HeldAgree
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Contract
public import ProverAsm.Runtime.X64.Confined

/-!
# `walk::<Segment>` under a run (x86-64): the bytes that a handler takes

`HBytes E z`: the handler's frame, its callees' stack and the segment's machine are bytes of the run `E`, so a walk over them is one of `E` (`At2.walkE`).
`HIn E z`: these bytes, and room in the segment's lists for what the handler adds until its next step (`Room`).
`ExecErrorNewE`, `CacheInsertE`: `ExecErrorNewSpec`, `CacheInsertSpec` under `E`; `.of_seq` for the program's own run.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The run `E` may read the bytes `X` in every state. -/
def Reads (E : RunCfg) (X : BitVec 64 → Prop) : Prop := ∀ d q, X q → E.Rd d q

/-- The run `E` may read and write the bytes `X` in every state. -/
def Owns (E : RunCfg) (X : BitVec 64 → Prop) : Prop := ∀ d q, X q → E.Rd d q ∧ E.Wr d q

/-- The run `E` may read and write the `n` bytes at `b` in the state's memory `d`. -/
def Has (E : RunCfg) (d : DataMem) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, E.Rd d (b + BitVec.ofNat 64 i) ∧ E.Wr d (b + BitVec.ofNat 64 i)

/-- **Frozen bytes are shared blocks**: `G`, the g-power table's, or `bounded_dlog`'s table's once it is published (`TABLE` holds `tb` in `d0`, and `d` has the
same bytes there). -/
def FrozenIsTable [Kraken.Labels] (E : RunCfg) (G : BitVec 64 → Prop) : Prop :=
  ∀ σ d0 d tb, DlogTableAt σ d0 tb → (∀ q, TableMem tb q → d.get? q = d0.get? q) → ∀ q, E.Frozen d q → TableMem tb q ∨ G q

/-- **The handler's frame, its callees' stack and the segment's machine are the run `E`'s bytes.** The segment's blocks are not here: they are live
(`RunCfg.Ok.live`). -/
structure HBytes [Kraken.Labels] (E : RunCfg) (z : HCtx) : Prop where
  rt : z.rt = E.rt
  frame : ∀ q, InRange (frameReg z.R).1 (frameReg z.R).2 q → E.Stk q
  below : ∀ q, InRange (z.R - 8#64 - BitVec.ofNat 64 z.S) (z.S + 8) q → E.Stk q
  seg : Owns E (InRange z.sa segBytes)
  own : Owns E (OwnCells z.s.seg z.pg z.n)
  cells : ∀ k < pageCells * z.n, segReads z.s.seg k = true → Reads E (InRange (cellAddr z.pg k) cellBytes)
  pgt : Reads E (InRange z.pgt (8 * z.n))
  ga : Reads E (InRange z.ga gpowBytes)
  gblocks : Reads E (InRegions (z.gh.blocks z.s.mem.g))
  /-- The static empty groups of the segment's tables. -/
  empty : ∀ e ∈ emptyCtrls z.h, Reads E (InRange e 16)
  consts : Reads E ConstByte
  pools : Reads E (InRegions walkRo)
  errConsts : Reads E (InRegions errConstRegions)
  /-- Frozen bytes are the g-power table's blocks, or `bounded_dlog`'s table once it is published. -/
  frozen : FrozenIsTable E (InRegions (z.gh.blocks z.s.mem.g))
  /-- The program's sites, which `ExecError::new` reads. -/
  sites : ∀ d : DataMem, (∀ q, ¬ InRange (frameReg z.R).1 (frameReg z.R).2 q → d.get? q = z.m0.dmem.get? q) →
    Reads E (sitesFoot d (BitVec.ofNat 64 z.prog))
  /-- The names in the sites are short, if the run needs it. -/
  short : ∀ d : DataMem, (∀ q, ¬ InRange (frameReg z.R).1 (frameReg z.R).2 q → d.get? q = z.m0.dmem.get? q) →
    Short E (sitesFoot d (BitVec.ofNat 64 z.prog))
  /-- Each own cell is in the page table, so no lookup of its page panics. -/
  paged : ∀ k, segOwn z.s.seg k = true → k < pageCells * z.n

/-- **What a handler takes of the run `E`**: its bytes (`HBytes`), and room for one element more in the segment's lists, so that a growth is valid, if the run
needs it. -/
structure HIn [Kraken.Labels] (E : RunCfg) (z : HCtx) : Prop extends HBytes E z where
  room : Room E z.s 1 1

/-- **The bytes that `ExecError::new` takes** beside the runtime's (`ErrNewPre`): its stack, the error, the fault, the program's sites, its strings. -/
structure ErrIn [Kraken.Labels] (E : RunCfg) (σ : RtState) (S : Nat) (m : MachineData) : Prop where
  stk : E.OnStk S m
  out : Owns E (InRange (reg m .rdi) errBytes)
  fault : Reads E (InRange (reg m .rcx) faultBytes)
  sites : Reads E (sitesFoot m.dmem (reg m .rsi))
  consts : Reads E (InRegions errConstRegions)
  /-- No byte that the allocator may hand out is frozen. -/
  thaw : Thaw E σ S m fun _ ↦ False
  /-- The names in the sites are short, if the run needs it. -/
  short : Short E (sitesFoot m.dmem (reg m .rsi))

/-- **`ExecError::new`'s contract under the run `E`.** -/
def ExecErrorNewE [Host] (E : RunCfg) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, E.SpecStop (Kraken.label! execErrorNewLabel) (fun m ↦ ErrNewPre rt S σ m ∧ ErrIn E σ S m)
    (fun m m' ↦ ErrNewPost rt S σ (fun i ↦ m.dmem.get? (reg m .rcx + BitVec.ofNat 64 i)) m m')

/-- **The bytes that an insert in the table at RDI takes** beside its block, which is live: its stack, the header, its pools, the static empty
group, nothing frozen in what it may write. -/
structure TableIn [Kraken.Labels] (E : RunCfg) (σ : RtState) (S size : Nat) (pools : List (Label × List UInt8)) (ctrl : BitVec 64) (mask : Nat) (m : MachineData) : Prop where
  stk : E.OnStk S m
  hdr : Owns E (InRange (reg m .rdi) 32)
  pools : Reads E (InRegions (HashTable.poolRegions pools))
  empty : mask = 0 → Reads E (InRange ctrl 16)
  thaw : Thaw E σ S m fun q ↦ InRange (reg m .rdi) 32 q ∨ InRegions (HashTable.block size ctrl mask) q

/-- **The cache insert's contract under the run `E`.** No two keys of the table have the same value (`CacheSound`), so its items are at most `2 ^ 32`
and its growth cannot overflow. -/
def CacheInsertE [Host] (E : RunCfg) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ ctrl (t : HashTable.RawTable UInt64 UInt32) mp, E.SpecStop (Kraken.label! cacheInsertLabel)
    (fun m ↦ HashTable.TablePre 16 (HashTable.bytesE enc64) foldHash64 cachePools (fun _ ↦ True) rt S σ ctrl t mp m ∧ TableIn E σ S 16 cachePools ctrl t.mask m ∧
      ∀ k k' v, mp k = some v → mp k' = some v → k = k')
    (fun m m' ↦ HashTable.TablePost 16 (HashTable.bytesE enc64) foldHash64 0 rt S σ ctrl t
      (fun k ↦ if k = (cacheArgs m).1 then some (cacheArgs m).2 else mp k) m m' ∧ HoleKept m m')

end

public section

variable {E : RunCfg} {z : HCtx}

/-- Bytes that the run's owner may read, or of its stack, are the run's to read. -/
theorem Reads.of [Host] (hE : E.Ok) {X : BitVec 64 → Prop} (h : ∀ q, X q → E.RB q ∨ E.Stk q) : Reads E X := fun d q hq ↦
  (h q hq).elim (hE.own d q) fun h ↦ (hE.stk d q h).1

/-- Bytes that the run's owner may read and write, or of its stack, are the run's. -/
theorem Owns.of [Host] (hE : E.Ok) {X : BitVec 64 → Prop} (h : ∀ q, X q → E.RB q ∧ E.WB q ∨ E.Stk q) : Owns E X := fun d q hq ↦
  (h q hq).elim (fun h ↦ ⟨hE.own d q h.1, hE.ownW d q h.2⟩) (hE.stk d q)

theorem Owns.has {b : BitVec 64} {n : Nat} (h : Owns E (InRange b n)) (d : DataMem) : Has E d b n := fun _ hi ↦ h d _ (inRange_at _ hi)

/-- A part of a range. -/
theorem Has.sub {d : DataMem} {b : BitVec 64} {n o k : Nat} (h : Has E d b n) (hk : o + k ≤ n) : Has E d (b + BitVec.ofNat 64 o) k := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

/-- **A live block is the run's** where nothing in it is frozen. -/
theorem has_live [Host] (hE : E.Ok) {σ : RtState} {d : DataMem} (hinv : E.rt.Inv σ d) (hla : LiveApart σ d) {b : Region} (hb : b ∈ σ.live)
    (hf : ∀ q, InRange b.1 b.2 q → ¬ E.Frozen d q) : Has E d b.1 b.2 := fun _ hi ↦
  (hE.live σ d hinv hla _ ⟨b, hb, inRange_at _ hi⟩).imp_right fun h ↦ h (hf _ (inRange_at _ hi))

/-- **The segment's regions are off the table.** -/
theorem SegHeld.off_table [Kraken.Labels] {σ : RtState} {d : DataMem} {sa : BitVec 64} {hd : SegHdrs} {s : SegMem GPow} {pg : Nat → BitVec 64}
    {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr} {tb : Option GPowHdr} (H : SegHeld σ d sa hd s pg pgt ga n gh tb) {q : BitVec 64}
    (hq : InRegions (segRegions sa ga pgt n pg hd gh s.mem.g) q) : ¬ TableMem tb q := by
  obtain ⟨b, hm, hq⟩ := hq
  have hT := H.table
  rintro (ht | ⟨x, rfl, y, hy, ht⟩)
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (H.disj.1 b hm) hT.2.1 (H.offTable b hm).1 hq ht
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (H.disj.1 b hm) (hT.2.2.2.2.2.2.2.2.1.1 y (List.mem_cons_of_mem _ hy))
      ((H.offTable b hm).2 x rfl y hy) hq ht

/-- The segment and its blocks are off the g-power table's blocks. -/
theorem SegHeld.off_g [Kraken.Labels] {σ : RtState} {d : DataMem} {sa : BitVec 64} {hd : SegHdrs} {s : SegMem GPow} {pg : Nat → BitVec 64}
    {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr} {tb : Option GPowHdr} (H : SegHeld σ d sa hd s pg pgt ga n gh tb) {q : BitVec 64}
    (hq : InRange sa segBytes q ∨ InRegions hd.blocks q) : ¬ InRegions (gh.blocks s.mem.g) q := by
  rintro ⟨y, hy, hin⟩
  have hap := (List.pairwise_append.1 (show List.Pairwise _ (((sa, segBytes) :: (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ hd.blocks) ++
    gh.blocks s.mem.g) from H.disj.2)).2.2
  have hny : NoWrap y.1 y.2 := H.disj.1 y (List.mem_append_right _ hy)
  rcases hq with h | ⟨b, hb, h⟩
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (H.disj.1 _ List.mem_cons_self) hny
      (hap (sa, segBytes) (List.mem_append_left _ List.mem_cons_self) y hy) h hin
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (H.disj.1 _ (mem_segRegions hb)) hny
      (hap b (List.mem_append_right _ hb) y hy) h hin

/-- **No byte of the segment's blocks is frozen.** -/
theorem SegHeld.not_frozen [Kraken.Labels] {σ : RtState} {d : DataMem} {sa : BitVec 64} {hd : SegHdrs} {s : SegMem GPow} {pg : Nat → BitVec 64}
    {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr} {tb : Option GPowHdr} (H : SegHeld σ d sa hd s pg pgt ga n gh tb) (hfz : FrozenIsTable E (InRegions (gh.blocks s.mem.g)))
    {b : Region} (hb : b ∈ hd.blocks) {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬ E.Frozen d q := fun hf ↦
  (hfz σ d d tb H.table (fun _ _ ↦ rfl) q hf).elim (H.off_table ⟨b, mem_segRegions hb, hq⟩) (H.off_g (.inr ⟨b, hb, hq⟩))

/-- **`Thaw` from shared blocks that the call may not write.** -/
theorem thaw_of [Kraken.Labels] {G : BitVec 64 → Prop} (hfz : FrozenIsTable E G) {σ σ0 : RtState} {S : Nat} {m : MachineData} {tb : Option GPowHdr} (hT : DlogTableAt σ0 m.dmem tb)
    {X : BitVec 64 → Prop} (hoff : ∀ q, TableMem tb q ∨ G q → ¬ CallW σ S m X q) : Thaw E σ S m X := fun d hd q hq hf ↦
  hoff q (hfz σ0 m.dmem d tb hT (fun p hp ↦ hd p (hoff p (.inl hp))) q hf) hq

/-- **A call on the segment that writes `X` of the segment and its blocks** freezes nothing that it may write. -/
theorem SegOn.thaw [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {sa : BitVec 64} {hd : SegHdrs} {s : SegMem GPow}
    {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr} {tb : Option GPowHdr} {m : MachineData}
    (hfz : FrozenIsTable E (InRegions (gh.blocks s.mem.g))) (O : SegOn rt S σ sa hd s pg pgt ga n gh tb m) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → InRange sa segBytes q ∨ InRegions hd.blocks q) :
    Thaw E σ S m X := thaw_of hfz O.held.table fun q hq hw ↦ by
  obtain ⟨h1, h2, h3⟩ := O.foot (p := q) (hq.elim (fun h ↦ .inr (.inl h)) fun ⟨b, hb, h⟩ ↦ .inl ⟨b, List.mem_append_right _ hb, h⟩)
  rcases hw with h | h | h | h
  · exact h1 h
  · exact h2 (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
  · refine hq.elim (O.held.off_table ?_) (O.held.off_g (hX q h))
    exact (hX q h).elim (fun h ↦ ⟨_, List.mem_cons_self, h⟩) fun ⟨b, hb, h⟩ ↦ ⟨b, mem_segRegions hb, h⟩
  · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome h3 h

theorem HBytes.not_frozen [Kraken.Labels] (h : HBytes E z) {σ : RtState} {d : DataMem} {hd : SegHdrs} {s : SegMem GPow} {tb : Option GPowHdr}
    (H : SegHeld σ d z.sa hd s z.pg z.pgt z.ga z.n z.gh tb) (hg : s.mem.g = z.s.mem.g) {b : Region} (hb : b ∈ hd.blocks) {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬ E.Frozen d q :=
  SegHeld.not_frozen H (hg ▸ h.frozen) hb hq

/-- **A block of the segment's tables is the run's.** -/
theorem HBytes.has_block [Host] (h : HBytes E z) (hE : E.Ok) {σ : RtState} {d : DataMem} {hd : SegHdrs} {s : SegMem GPow} {tb : Option GPowHdr}
    (hinv : z.rt.Inv σ d) (hla : LiveApart σ d) (H : SegHeld σ d z.sa hd s z.pg z.pgt z.ga z.n z.gh tb) (hg : s.mem.g = z.s.mem.g) {b : Region} (hb : b ∈ hd.blocks) :
    Has E d b.1 b.2 := has_live hE (h.rt ▸ hinv) hla (H.live b hb).1 fun _ hq ↦ h.not_frozen H hg hb hq

/-- An own cell of the segment is the run's. -/
theorem HBytes.has_cell [Kraken.Labels] (h : HBytes E z) {k : Nat} (hk : k < pageCells * z.n) (ho : segOwn z.s.seg k = true) (d : DataMem) :
    Has E d (cellAddr z.pg k) cellBytes := fun _ hi ↦ h.own d _ ⟨k, hk, ho, inRange_at _ hi⟩

/-- **A call into the runtime that is given nothing keeps the claim's memory** (`RunCfg.Full`). -/
theorem HBytes.kept [Kraken.Labels] (h : HBytes E z) (hF : E.Full) {S : Nat} {σ σ' : RtState} {m m' : MachineData}
    {G : BitVec 64 → Prop} (hp : RtPre z.rt S σ m) (hrt : RtPost z.rt S σ σ' G m m') : Kept m.dmem m'.dmem :=
  hF.kept (h.rt ▸ hp.2.1) (h.rt ▸ hrt.2.1) hrt.2.2.1 (G := fun _ ↦ False) (fun _ h ↦ h.elim) hrt.1.2

/-- A callee's stack, from RSP at the frame's return slot. -/
theorem HBytes.onStk [Kraken.Labels] (h : HBytes E z) {m : MachineData} (hr : rspOf m = z.R - 8#64) : E.OnStk z.S m := fun q hq ↦ by
  unfold scratchRet at hq
  rw [hr] at hq
  exact h.below q hq

/-- **What `ExecError::new` takes at a handler's call**: the error and the fault in the frame. -/
theorem HBytes.errIn [Host] (h : HBytes E z) (hE : E.Ok) {m : MachineData} (hr : rspOf m = z.R - 8#64)
    (hd : ∀ q, ¬ InRange (frameReg z.R).1 (frameReg z.R).2 q → m.dmem.get? q = z.m0.dmem.get? q)
    (hdi : ∀ q, InRange (reg m .rdi) errBytes q → InRange (frameReg z.R).1 (frameReg z.R).2 q)
    (hcx : ∀ q, InRange (reg m .rcx) faultBytes q → InRange (frameReg z.R).1 (frameReg z.R).2 q)
    (hsi : reg m .rsi = BitVec.ofNat 64 z.prog) {rt : Runtime} {σ : RtState} {hd' : SegHdrs} {s : SegMem GPow} {tb : Option GPowHdr}
    (O : SegOn rt z.S σ z.sa hd' s z.pg z.pgt z.ga z.n z.gh tb m) (hg : s.mem.g = z.s.mem.g) : ErrIn E σ z.S m where
  stk := h.onStk hr
  out d q hq := hE.stk d q (h.frame q (hdi q hq))
  fault d q hq := (hE.stk d q (h.frame q (hcx q hq))).1
  sites := by rw [hsi]; exact h.sites _ hd
  short := by rw [hsi]; exact h.short _ hd
  consts := h.errConsts
  thaw := SegOn.thaw (hg ▸ h.frozen) O fun _ h ↦ h.elim

/-- **What the cache insert takes at a handler's call.** -/
theorem HBytes.cacheIn [Kraken.Labels] (h : HBytes E z) (hnw : NoWrap z.sa segBytes) {m : MachineData} (hr : rspOf m = z.R - 8#64)
    (hdi : reg m .rdi = z.sa + 192#64) {rt : Runtime} {σ : RtState} {s : SegMem GPow} {tb : Option GPowHdr}
    (O : SegOn rt z.S σ z.sa z.h s z.pg z.pgt z.ga z.n z.gh tb m) (hg : s.mem.g = z.s.mem.g) : TableIn E σ z.S 16 cachePools z.h.cx.ctrl z.h.cx.t.mask m :=
  have hw : ∀ q, InRange (reg m .rdi) 32 q → InRange z.sa segBytes q := fun q hq ↦
    inRange_of_off (o := 192) (k := 32) hnw (by decide) (by rw [hdi] at hq; exact hq)
  {
  stk := h.onStk hr
  hdr d q hq := h.seg d q (hw q hq)
  pools d q := fun ⟨r, hr, hq⟩ ↦ h.pools d q ⟨r, by simp [walkRo, segPoolRegions, hr], hq⟩
  empty hm := h.empty _ (by simp [emptyCtrls, hm])
  thaw := SegOn.thaw (hg ▸ h.frozen) O fun q hq ↦ hq.elim
    (fun hq ↦ .inl (hw q hq))
    fun ⟨b, hb, hin⟩ ↦ .inr ⟨b, by simp [SegHdrs.blocks, hb], hin⟩ }

/-- The two callees for the program's own run. -/
theorem ExecErrorNewE.of_seq [Host] {rt : Runtime} {S : Nat} (h : ExecErrorNewSpec rt S) : ExecErrorNewE (seqStopCfg rt) rt S :=
  fun σ m hm ↦ h σ m hm.1

theorem CacheInsertE.of_seq [Host] {rt : Runtime} {S : Nat} (h : CacheInsertSpec rt S) : CacheInsertE (seqStopCfg rt) rt S :=
  fun σ ctrl t mp m hm ↦ h σ ctrl t mp m hm.1

/-- **A cut whose only region is the frame is within the run's bytes.** -/
theorem HBytes.cut [Host] (h : HBytes E z) (hE : E.Ok) {A : Cut} {g : Nat → BitVec 64} (hr : A.regions g = [(z.R - 8#64, FrameAddress.frameBytes + 8)]) (d : DataMem) :
    A.In (E.Rd d) (E.Wr d) g := by
  intro r b n hb i hi
  rw [hr] at hb
  obtain ⟨rfl, rfl⟩ : z.R - 8#64 = b ∧ FrameAddress.frameBytes + 8 = n := by
    cases r with
    | zero => simpa using hb
    | succ r => simp at hb
  have := hE.stk d _ (h.frame _ (inRange_at _ hi))
  exact ⟨this.1, fun _ ↦ this.2⟩

/-- A word a load from a region of `n ≤ 8` bytes reads. -/
theorem wordAt_load [Kraken.Labels] {env : Env} {r o n : Nat} {b : BitVec 64} (hb : env.base r = b)
    (hmap : Mapped env.mem0 (b + BitVec.ofNat 64 o) n) (hn : n ≤ 8) :
    WordAt env.mem0 (b + BitVec.ofNat 64 o) n (env.load r o n).toNat := by
  refine ⟨hmap, ?_⟩
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact lt_of_lt_of_le (ProverX64V3Clmul.Trace.wordOf_lt' _ _ _)
    (by calc 256 ^ n ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hn
      _ = 2 ^ 64 := by norm_num)

end

end ProverX64V3Clmul.Execute.SegWalk
