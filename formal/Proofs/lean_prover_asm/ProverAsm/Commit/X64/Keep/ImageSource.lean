module

public import ProverAsm.Commit.X64.Keep.InTaskImage
public import ProverAsm.Commit.X64.Keep.ReadPlace
import ProverAsm.Heavy

/-!
# What the commitment reads of the loaded image, by source

`commit_keeping` and its callees read objects of the loaded image that `CommitPre` does not give: `absorb`'s tables
other than the round constants, the `call_mut` slot of the vtable that `OnceLock::initialize` passes, the GOT slot of
`__errno_location`, and the `tls_index` of `SCRATCH`. `ImageSource` is what is missing, in two parts:

- `ImageAt`: what a check of the linked file can give, and the loader puts in memory: bytes, and addresses against the
  other linked objects (`LinkOff`). It names no runtime state, no stack and no thread's block.
- `ImageKept`: what the run must keep: for each object, that it is off the stack, off the runtime's memory and the live
  heap blocks, and off the workers' thread-local bytes (`RunOff`); that the runtime's `off` is `SCRATCH`'s linked
  offset; and that the dispatcher's `IN_TASK` byte is in none of the read-only regions listed.

**What is proved and not asked.** The pool's memory, the threads' records and the scratches' lines are live blocks
(`PoolLive`, `TlsScratch`), so `RunOff` gives the start's separations (`RunOff.start`, `RunOff.cellOff`).
`CommitPre` gives the word of the `call_mut` slot, and with two threads or more most of the place of
`__errno_location`'s slot.

- `ImageSource.readStart`, `.readGot`, `.readStatics`, `.readImage`: the premises of the sink's proofs.
- `ImageAt.of_same`: the first part along memory that keeps the image's bytes, as from the entry to this start.
- `OffHeap.step`: the heap's clause along a call of the runtime that takes nothing.

`EntryPre` says nothing of these bytes (`ProverX64V3Clmul/Shim/EntryImage.lean`). `imageSource_of_held`
(`Contract/Prove/HoldCommit.lean`) gives `ImageSource` from a condition on the loaded image and on the prover's memory.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-! ## The heap's clause -/

/-- The byte `q` is none of the runtime's and in no live heap block. -/
def OffHeap (σ : RtState) (q : BitVec 64) : Prop := ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q

/-- **A mapped byte off the heap stays off it** across a call from `m` that gives the runtime nothing and whose new
blocks come from the runtime. -/
theorem OffHeap.step {σ σ' : RtState} {m : MachineData} {q : BitVec 64} (h : OffHeap σ q)
    (hm : (m.dmem.get? q).isSome) (hg : NoGift σ σ' m) (hn : NewFromRt σ σ' m) : OffHeap σ' q := by
  have hno : ¬ (σ.own q ∨ (m.dmem.get? q).isNone) := fun hx => hx.elim h.1 (ProverAsm.Runtime.not_none_of_some hm)
  refine ⟨fun ho => hno (hg q ho), fun b hb hin => ?_⟩
  by_cases hb0 : b ∈ σ.live
  · exact h.2 b hb0 hin
  · exact hno (hn b hb hb0 q hin)

/-- The targets of the jump table `.LJTI627_0`, in `GatheredPass::run`'s job (`RunClosure0`). -/
def runClosureJt : List Label := [".LRunClosure0_20", ".LRunClosure0_56", ".LRunClosure0_55", ".LRunClosure0_20"]

section
variable [Kraken.Labels]

/-! ## The two parts -/

/-- The statics that a dispatch reads, at their linked addresses. -/
abbrev dispatchStatics : List (BitVec 64 × Nat) :=
  [(addrOf topologyLabel, topoBytes), (addrOf poolLabel, poolStaticBytes),
    (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8)]

/-- The statics that a worker's thread may write, at their linked addresses. -/
abbrev threadStatics : List (BitVec 64 × Nat) := startStatics.map fun l => (addrOf l.1, l.2)

/-- **The linked place of the read-only region `r`**: off the runtime's GOT slots, and off the statics that a dispatch
reads or a thread writes. A statement on addresses of the linked file only. -/
structure LinkOff (r : BitVec 64 × Nat) : Prop where
  got : GotApart r.1 r.2
  statics : ∀ q, InRange r.1 r.2 q → ¬ InRegions (dispatchStatics ++ threadStatics) q

/-- **The region `r` in the run**, at the start `m0` with the runtime at `σ0`, `T` workers and the scratches `sc`:

- `stack`: off the callees' stack and the frame;
- `heap`: off the runtime's memory and the live heap blocks;
- `tls`: off each worker's `SCRATCH` cell and thread-local words. -/
structure RunOff (S : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (r : BitVec 64 × Nat) :
    Prop where
  stack : ∀ q, InRange r.1 r.2 q → ¬ scratch m0 S q ∧ ¬ Fragment.InFrag m0 2888 q
  heap : ∀ q, InRange r.1 r.2 q → OffHeap σ0 q
  tls : ∀ q, InRange r.1 r.2 q → ∀ i < T, ¬ TlsByte sc i q

/-- **The jump table `.LJTI627_0`** in the memory `d`: its 16 bytes do not wrap around, and its word `i` is the distance
of the target `i` from the table. -/
def RunClosureJtAt (d : DataMem) : Prop :=
  NoWrap (addrOf ".LJTI627_0") 16 ∧ ∀ i (h : i < runClosureJt.length), ∃ v,
    ProverAsm.Runtime.WordAt d (addrOf ".LJTI627_0" + BitVec.ofNat 64 (4 * i)) 4 v ∧
      (BitVec.ofNat 32 v).signExtend 64 + addrOf ".LJTI627_0" = addrOf runClosureJt[i]

/-- **The linked file's part**, in the memory `d`, for `T` threads:

- `tab`: `absorb`'s tables but the round constants hold their bytes, aligned, without wrapping, in their linked place;
- `slot`: the linked place of the `call_mut` slot;
- `apart`: the tables and the slot are pairwise apart;
- `sinkVt`: the `call` slot of the sink's vtable is in none of the tables, not in the `call_mut` slot and not in the GOT
  slot of `__errno_location`;
- `inputs`: nor are `transform`'s tables and `SCRATCH`'s `tls_index`;
- `errnoWrap`, `errnoStatics`: the GOT slot of `__errno_location` does not wrap around and is off the statics that a
  dispatch reads;
- `errnoOne`: with one thread, that slot is data memory and is off the runtime's slots;
- `index`, `indexOff`: `SCRATCH`'s `tls_index`, its offset word `0`, in its linked place. The linker must keep the
  access: where it replaces it, the file has no such words;
- `runJt`, `runJtOff`: the jump table of the gathered pass's job holds its targets, in its linked place;
- `cxa`: `__cxa_thread_atexit_impl` is linked. -/
structure ImageAt (T : Nat) (d : DataMem) : Prop where
  tab : ∀ t ∈ absorbTables, t.1 ≠ ProverAsm.Statement.Keccak.rcLabel →
    ProverAsm.Statement.TableDataAt d t ∧ NoWrap (Kraken.label! t.1).toBitVec t.2.length ∧
      LinkOff ((Kraken.label! t.1).toBitVec, t.2.length)
  slot : LinkOff claimOnceSlot
  apart : (ProverAsm.Statement.tableRegions absorbTables ++ [claimOnceSlot]).Pairwise
    fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  sinkVt : ∀ q, InRange commitSinkSlot.1 8 q → ¬ InRegions sinkRo q
  inputs : ∀ r ∈ ProverAsm.Statement.tableRegions transformTables ++ [(addrOf scratchTlsIndexLabel, 16)], ∀ q,
    InRange r.1 r.2 q → ¬ InRegions sinkRo q
  errnoWrap : NoWrap (gotAddr "__errno_location") 8
  errnoStatics : ∀ q, InRange (gotAddr "__errno_location") 8 q → ¬ InRegions dispatchStatics q
  errnoOne : T < 2 → Mapped d (gotAddr "__errno_location") 8 ∧ GotApart (gotAddr "__errno_location") 8
  index : ProverAsm.Statement.TlsIndexAt d (addrOf scratchTlsIndexLabel)
  indexOff : LinkOff (addrOf scratchTlsIndexLabel, 16)
  runJt : RunClosureJtAt d
  runJtOff : LinkOff (addrOf ".LJTI627_0", 16)
  cxa : CxaThreadAtexitLinked

/-- **The run's part**, at the start `m0`:

- `tab`, `slot`, `index`, `runJt`: `RunOff` of the tables, the `call_mut` slot, `SCRATCH`'s `tls_index` and the jump
  table `.LJTI627_0`;
- `errnoOne`: `RunOff` of the GOT slot of `__errno_location` with one thread;
- `errnoCell`: with two threads or more, that slot is off the dispatcher's `WORKER_ID`;
- `dtpoff`: the scratches' `off` is `SCRATCH`'s linked offset;
- `inTask`, `inTaskIndex`, `inTaskRunJt`, `inTaskRead`: the dispatcher's `IN_TASK` byte is in none of `transform`'s
  tables, not in the `call` slots of `transform`'s vtables (`InTaskImage`, for each number of threads), not in
  `SCRATCH`'s `tls_index`, not in that jump table, not in what the sink's code only reads (`sinkRo`), and not in the
  `call` slot of the sink's vtable. These speak of addresses only, and Prove's image condition gives them
  (`Contract/Prove/ImageTransform.lean`). -/
structure ImageKept (S : Nat) (σ0 : RtState) (T : Nat) (cell : BitVec 64) (sc : Scratches) (m0 : MachineData) :
    Prop where
  tab : ∀ t ∈ absorbTables, t.1 ≠ ProverAsm.Statement.Keccak.rcLabel →
    RunOff S σ0 T sc m0 ((Kraken.label! t.1).toBitVec, t.2.length)
  slot : RunOff S σ0 T sc m0 claimOnceSlot
  errnoOne : T < 2 → RunOff S σ0 T sc m0 (gotAddr "__errno_location", 8)
  errnoCell : 2 ≤ T → ∀ q, InRange (gotAddr "__errno_location") 8 q → ¬ InRange cell 8 q
  index : RunOff S σ0 T sc m0 (addrOf scratchTlsIndexLabel, 16)
  runJt : RunOff S σ0 T sc m0 (addrOf ".LJTI627_0", 16)
  dtpoff : ScratchDtpoff sc.off
  inTask : ∀ n, InTaskImage n (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  inTaskIndex : ¬ InRange (addrOf scratchTlsIndexLabel) 16 (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  inTaskRunJt : ¬ InRange (addrOf ".LJTI627_0") 16 (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  inTaskRead : ¬ InRegions (commitSinkSlot :: sinkRo) (sc.tbs 0 + addrOf inTaskDtpoffLabel)

/-- **What the commitment needs of the loaded image** and `CommitPre` does not give, at the start `m0`: the linked
file's part (`ImageAt`) and the run's part (`ImageKept`). -/
structure ImageSource (S : Nat) (σ0 : RtState) (T : Nat) (cell : BitVec 64) (sc : Scratches) (m0 : MachineData) :
    Prop where
  link : ImageAt T m0.dmem
  run : ImageKept S σ0 T cell sc m0

end

/-! ## The linked file's part along the run -/

section
variable [Host]


/-- The regions whose bytes `ImageAt` states. -/
def imageBytes : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.tableRegions absorbTables ++
    [(gotAddr "__errno_location", 8), (addrOf scratchTlsIndexLabel, 16), (addrOf ".LJTI627_0", 16)]

/-- **The linked file's part in memory that keeps the bytes that `ImageAt` states**: the tables but the round constants,
`SCRATCH`'s `tls_index`, the jump table, and, with one thread, the GOT slot of `__errno_location`. -/
theorem ImageAt.of_kept {T : Nat} {d d' : DataMem} (h : ImageAt T d)
    (htab : ∀ t ∈ absorbTables, t.1 ≠ ProverAsm.Statement.Keccak.rcLabel → ∀ q,
      InRange (Kraken.label! t.1).toBitVec t.2.length q → d'.get? q = d.get? q)
    (herr : T < 2 → ∀ q, InRange (gotAddr "__errno_location") 8 q → d'.get? q = d.get? q)
    (hidx : ∀ q, InRange (addrOf scratchTlsIndexLabel) 16 q → d'.get? q = d.get? q)
    (hjt : ∀ q, InRange (addrOf ".LJTI627_0") 16 q → d'.get? q = d.get? q) : ImageAt T d' :=
  { h with
    runJt := ⟨h.runJt.1, fun i hi => by
      obtain ⟨v, hw, he⟩ := h.runJt.2 i hi
      have hi' : i < 4 := hi
      refine ⟨v, hw.of_agree fun k hk => ?_, he⟩
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact hjt _ (Runtime.inRange_add (by omega))⟩
    tab := fun t ht hl => ⟨⟨fun i hi => (htab t ht hl _ (Runtime.inRange_add hi)).trans ((h.tab t ht hl).1.1 i hi),
      (h.tab t ht hl).1.2⟩, (h.tab t ht hl).2⟩
    errnoOne := fun hT => ⟨fun i hi => by
      rw [herr hT _ (Runtime.inRange_add hi)]
      exact (h.errnoOne hT).1 i hi, (h.errnoOne hT).2⟩
    index := ⟨fun i hi => by
      rw [hidx _ (Runtime.inRange_add hi)]
      exact h.index.1 i hi, h.index.2.1, h.index.2.2.of_agree fun i hi => by
        rw [ProverAsm.Runtime.add_ofNat_add]
        exact hidx _ (Runtime.inRange_add (by omega))⟩ }

/-- **The linked file's part in memory that keeps the image's bytes.** -/
theorem ImageAt.of_same {T : Nat} {d d' : DataMem} (h : ImageAt T d)
    (hs : ∀ r ∈ imageBytes, ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q) : ImageAt T d' :=
  h.of_kept
    (fun t ht _ => hs ((Kraken.label! t.1).toBitVec, t.2.length)
      (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))
    (fun _ => hs (gotAddr "__errno_location", 8) (List.mem_append_right _ List.mem_cons_self))
    (hs (addrOf scratchTlsIndexLabel, 16) (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (hs (addrOf ".LJTI627_0", 16)
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

/-! ## The separations at the start -/

section
variable {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {r : BitVec 64 × Nat} {q : BitVec 64}

theorem LinkOff.dispatch (h : LinkOff r) (hq : InRange r.1 r.2 q) : ¬ InRegions dispatchStatics q :=
  fun ⟨s, hs, hin⟩ => h.statics q hq ⟨s, List.mem_append_left _ hs, hin⟩

theorem LinkOff.thread (h : LinkOff r) (hq : InRange r.1 r.2 q) : ¬ InRegions threadStatics q :=
  fun ⟨s, hs, hin⟩ => h.statics q hq ⟨s, List.mem_append_right _ hs, hin⟩

/-- **A region's byte is off what the fragment writes** (`OffStart`). The pool's memory, the threads' records and the
scratches' lines are live blocks. The other bytes that a thread writes are its thread-local words and the statics
`threadStatics`. -/
theorem RunOff.start (hK : RunOff S σ0 T sc m0 r)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hq : InRange r.1 r.2 q)
    (hs : 2 ≤ T → ¬ InRegions threadStatics q) : OffStart S σ0 T pool wp sc m0 q := by
  have hcore := h.2.2.2.2.1.1
  have hlines := hcore.2.2.2.1
  have hlive := hcore.2.2.2.2.2.2.1
  obtain ⟨ho, hl⟩ := hK.heap q hq
  have ht := hK.tls q hq
  refine ⟨(hK.stack q hq).1, ho, ?_, ?_, (hK.stack q hq).2⟩
  · -- a scratch's cell or line
    rintro ⟨x, hx, hin⟩
    obtain ⟨i, hi, hx⟩ := List.mem_flatMap.mp hx
    have hi := List.mem_range.mp hi
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ht i hi (.inl hin)
    · rw [List.mem_singleton.mp hx] at hin
      have h1 : 0 < lineBytes * (sc.lines i).2 := pos_of_inRange hin
      have h2 : 0 < (sc.lines i).2 := by
        unfold lineBytes at h1
        omega
      exact hl _ ((hlines i hi).2.1 h2) hin
  · rintro (⟨hT, hp⟩ | ⟨hT, hp⟩)
    · -- the pool's memory
      obtain ⟨hpl, hwl, htl, -⟩ := hlive hT
      rcases hp with hp | hp | ⟨i, hi, hw, hp⟩
      · exact hl _ hpl hp
      · exact hl _ hwl hp
      · exact hl _ (htl i hi hw).1 (inRange_parker hp)
    · -- what the pool's threads write
      rcases hp with (⟨i, h0, hi, hp | ⟨l, hlm, hp⟩⟩ | ⟨l, hlm, hp⟩) | ⟨i, -, hi, hp⟩
      · exact hl _ ((hlive hT).2.2.2 i h0 hi).1 hp
      · exact ht i hi (.inr (.inr ⟨h0, l, hlm, hp⟩))
      · exact hs hT ⟨_, List.mem_map.mpr ⟨l, hlm, rfl⟩, hp⟩
      · exact ht i hi (.inr (.inl hp))

/-- **A region's byte is off the dispatcher's `WORKER_ID`.** -/
theorem RunOff.cellOff (hK : RunOff S σ0 T sc m0 r)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hq : InRange r.1 r.2 q) :
    ¬ InRange cell 8 q := fun hc => by
  have hcore := h.2.2.2.2.1.1
  obtain ⟨_, _, -, -, -, -, hT⟩ := hcore.1
  have e : cell = sc.tbs 0 + addrOf workerIdDtpoffLabel := hcore.2.2.2.2.1
  rw [e] at hc
  exact hK.tls q hq 0 hT (.inr (.inl hc))

/-- **A region's byte is off the call's stack and the return address**: these are the callees' stack and the frame's
first word. -/
theorem RunOff.scratchRet (hK : RunOff S σ0 T sc m0 r)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hq : InRange r.1 r.2 q) :
    ¬ ProverAsm.Runtime.scratchRet m0 S q := fun hs => by
  obtain ⟨h1, h2⟩ := hK.stack q hq
  have hF : FragmentFrame σ0 pool wp cell T sc S 2888 _ m0 _ := h.2.2.1
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hS0 := hstk.1
  have hS1 := hstk.2.1
  have hsub := Fragment.sub_toNat hS0
  unfold ProverAsm.Runtime.scratchRet at hs
  rw [inRange_iff (by rw [hsub]; omega), hsub] at hs
  by_cases hlt : q.toNat < (rspOf m0).toNat
  · refine h1 ?_
    unfold scratch
    rw [inRange_iff (by rw [hsub]; omega), hsub]
    omega
  · exact h2 (hF.inFrag_iff.mpr ⟨by omega, by omega⟩)

/-- A byte off the linked statics and off `WORKER_ID` is none of the statics that a dispatch reads. -/
theorem offStatics_of (hs : ¬ InRegions dispatchStatics q) (hc : ¬ InRange cell 8 q) : OffStatics cell q := by
  refine ⟨?_, fun hq => hs ⟨(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8),
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩⟩
  rintro (hq | hq | hq)
  · exact hs ⟨(addrOf topologyLabel, topoBytes), List.mem_cons_self, hq⟩
  · exact hs ⟨(addrOf poolLabel, poolStaticBytes), List.mem_cons_of_mem _ List.mem_cons_self, hq⟩
  · exact hc hq

/-! ## The premises of the sink's proofs -/

/-- **The read bytes' place at the start** (`ReadStart`). -/
theorem ImageSource.readStart (hI : ImageSource S σ0 T cell sc m0)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) : ReadStart S σ0 T pool wp sc m0 where
  tab t ht hl _ hq := ⟨mapped_at (mapped_of_bytes (hI.link.tab t ht hl).1.1) hq,
    (hI.run.tab t ht hl).start h hq fun _ => (hI.link.tab t ht hl).2.2.thread hq⟩
  slot _ hq := hI.run.slot.start h hq fun _ => hI.link.slot.thread hq
  errno hT _ hq := ⟨mapped_at (hI.link.errnoOne hT).1 hq,
    (hI.run.errnoOne hT).start h hq fun h2 => absurd hT (Nat.not_lt.mpr h2)⟩

/-- **The read bytes are apart from the runtime's GOT slots** (`ReadGot`). -/
theorem ImageSource.readGot (hI : ImageSource S σ0 T cell sc m0) : ReadGot T where
  tab t ht hl := (hI.link.tab t ht hl).2.2.got
  slot := hI.link.slot.got
  errno hT := (hI.link.errnoOne hT).2

/-- **The read bytes are off the statics that a dispatch reads** (`ReadStatics`). -/
theorem ImageSource.readStatics (hI : ImageSource S σ0 T cell sc m0)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) : ReadStatics cell where
  tab t ht hl _ hq := offStatics_of ((hI.link.tab t ht hl).2.2.dispatch hq) ((hI.run.tab t ht hl).cellOff h hq)
  slot _ hq := offStatics_of (hI.link.slot.dispatch hq) (hI.run.slot.cellOff h hq)
  errno q hq := offStatics_of (hI.link.errnoStatics q hq) <| (Nat.lt_or_ge T 2).elim
    (fun hT => (hI.run.errnoOne hT).cellOff h hq) fun hT => hI.run.errnoCell hT q hq

/-- **The read bytes' contents at the start** (`ReadImage`): the environment word is a word of the frame. -/
theorem ImageSource.readImage (hI : ImageSource S σ0 T cell sc m0)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) : ReadImage m0 where
  tab t ht hl := ⟨(hI.link.tab t ht hl).1, (hI.link.tab t ht hl).2.1, fun q hq he =>
    ((hI.run.tab t ht hl).stack q hq).2 (h.2.2.1.inFrag_slot (o := 296) (n := 8) (by decide) he)⟩
  slot q hq he := (hI.run.slot.stack q hq).2 (h.2.2.1.inFrag_slot (o := 296) (n := 8) (by decide) he)
  apart := hI.link.apart
  errno := hI.link.errnoWrap

end

end

end

#guard_axioms OffHeap.step
#guard_axioms ImageAt.of_same
#guard_axioms RunOff.start
#guard_axioms RunOff.cellOff
#guard_axioms RunOff.scratchRet
#guard_axioms ImageSource.readStart
#guard_axioms ImageSource.readGot
#guard_axioms ImageSource.readStatics
#guard_axioms ImageSource.readImage

end ProverAsm.Commit.X64.Keep
