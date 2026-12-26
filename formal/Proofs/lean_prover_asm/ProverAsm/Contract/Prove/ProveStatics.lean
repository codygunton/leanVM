module

public import ProverAsm.CommitImage
public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.Contract.Commit.TransformJobs
public import ProverAsm.Contract.Prove.Dispatch
public import ProverAsm.Contract.Prove.RoImage
public import ProverAsm.EntryChain
public import ProverX64V3Clmul.Execute.ExecOnce.EntryJumpTables

/-!
# What the link and the loader fix of `prove_execution`'s environment (`ProveStatics`)

`ProveFrame` and `ProveState` leave out what no code writes and no run decides: the loaded image's bytes, where its
sections lie, the loader's words. `ProveStatics E S m` is that part, for the pool `E`, at a call at `m` with `S` bytes
of stack. It is stated over the image itself (`ImageData`, `imageRo`), not over a list for each fragment: each
fragment's clause on a table, a jump table, a vtable or a `tls_index` is a case of it.

* `ProveStatics.keep`: it holds again at a callee whose stack is on the caller's, for a pool of the same dispatcher, in
  memory that agrees on `proveRo`. Every byte it reads is in `imageRo`, which `proveRo` holds.
* `proveStatics_of_entry`: it holds at a call of an entry, from the entry's premises and `ImageOpen`.
* `ProveStatics.relJt`, `jtBytes`: the image's relative jump tables, as `RelJtAt` and as bytes. The three that
  `prove_execution`'s fragments jump through: `gatheredJt` (`.LJTI627_0`, in `commit`), `pushTermsJT` (`.LJTI383_0`, in
  `prove_balance`) and `valueColumnRodata` (`.LJTI1183_0`, in `layout_of`).
* `ProveStatics.ro`, `ProveStatics.tableCall`: a callee's clauses on its read-only regions (`RegionsRo`), and
  `TablePre`'s, at `prove_execution`'s call.

`ImageOpen` holds the facts that no premise of the end statements gives. Its docstring names their producers.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.X64
open NativeRustcX64.BinaryBridge (RelroItem)
open ProverX64V3Clmul.Execute.ExecOnce (Rel32Near RelroNear RelroPlaced mem_relro rel32_word rel32_size toUInt8_mod)
open ProverAsm.Bus.X64.LayoutTables (ValueColumnJtElf valueColumnArms valueColumnRodata strRefs)
open ProverAsm.Bus.X64.LayoutOf.StackOffsets (poolWords labelAddr)
open ProverAsm.Contract.Commit.TransformJobs (GatheredJtElf gatheredArms gatheredJt)

@[expose] public section

variable [Kraken.Labels]

/-- The slice tables `layout_of` reads (`KECCAK_HEAD`, the tables' column names, `TOWER_LANES`), relocated tables that
the pinned assembly aligns to `8` (`.p2align 3`); `tableAlign` says `1`. -/
def sliceLabels : List Label :=
  [ProverAsm.Statement.Bus.keccakHeadLabel, ProverAsm.Statement.Bus.jumpColumnsLabel,
    ProverAsm.Statement.Bus.derefColumnsLabel, ProverAsm.Statement.Bus.setColumnsLabel,
    ProverAsm.Statement.Bus.arithColumnsLabel, ProverAsm.Statement.Bus.towerLanesLabel]

/-- **The facts of the link and the loader that the end statements' premises do not give.** OPEN, each with its
producer:
- `commit`: `CommitRoOpen` (`ProverAsm/CommitImage.lean` names each field's), its offset words the loader's
  (`LoaderTls`, held);
- `worker`: the offset word of `WORKER_ID`'s `tls_index`, also `LoaderTls`;
- `tlsStatics`: the `tls_index`es are off the statics (`ExecOnce.TlsOffStatics`, whose module is far above this one);
- `near`, `placed`: `relroNear_of_layout`, `relroPlaced_of_layout`, for a checked layout;
- `pools`: `stack_offsets`' constants at multiples of `8`, a check of the linked file (`tableAlign` says `1`);
- `slices`: the slice tables at multiples of `8`, a check of the linked file, as `pools`;
- `headEnd`: `KECCAK_HEAD`'s slice table ends below `2 ^ 64`, a check of the linked file;
- `cxa`: a fact of the C library (`cxaLinked_iff_slot`). -/
structure ImageOpen (d : DataMem) : Prop where
  commit : CommitRoOpen d
  worker : ProverAsm.Runtime.WordAt d (addrOf workerIdTlsIndexLabel + 8#64) 8 0
  tlsStatics : ∀ l ∈ tlsIndexSyms, ∀ r ∈ relroRegions proverData, Apart (addrOf l) 16 r.1 r.2
  near : RelroNear
  placed : RelroPlaced
  pools : ∀ p ∈ poolWords, (labelAddr p.1).toNat % 8 = 0
  slices : ∀ l ∈ sliceLabels, (addrOf l).toNat % 8 = 0
  headEnd : (addrOf ProverAsm.Statement.Bus.keccakHeadLabel).toNat +
    16 * (strRefs ProverAsm.Statement.Bus.keccakHeadNames).length < 2 ^ 64
  cxa : CxaThreadAtexitLinked

/-- **What the link and the loader fix of `prove_execution`'s environment**, for the pool `E`, at a call at `m` with
`S` bytes of stack:
- `data`: the image's tables hold their bytes;
- `place`: the read-only data (`proveRo`) is data memory that does not wrap around, off the GOT slots;
- `sections`: its sections are apart;
- `offStack`: no byte of the read-only data is on the call's stack;
- `inTask`, `inTaskGot`: the dispatcher's `IN_TASK` is no byte of the image and no GOT slot's;
- `dtp`: `SCRATCH` is at the offset that the code adds;
- `more`: the facts that no premise gives. -/
structure ProveStatics (E : PoolEnv) (S : Nat) (m : MachineData) : Prop where
  data : ImageData m
  place : ∀ r ∈ proveRo, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ GotApart r.1 r.2
  sections : ImageSectionsApart
  offStack : ∀ r ∈ proveRo, ∀ p, InRange r.1 r.2 p → ¬ scratchRet m S p
  inTask : ∀ r ∈ imageRegions, ¬ InRange r.1 r.2 (E.tb + addrOf inTaskDtpoffLabel)
  inTaskGot : GotApart (E.tb + addrOf inTaskDtpoffLabel) 1
  dtp : ScratchDtpoff E.sc.off
  more : ImageOpen m.dmem

/-! ## The read-only part's regions -/

theorem tls_imageRo {l : Label} (h : l ∈ tlsIndexSyms) : (addrOf l, 16) ∈ imageRo :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (f := fun t : BitVec 64 ↦ (t, 16)) (List.mem_map_of_mem (f := addrOf) h)))

theorem relro_imageRo {t : Label × List RelroItem} (h : t ∈ proverRelro) :
    (addrOf t.1, (t.2.map RelroItem.size).sum) ∈ imageRo :=
  List.mem_append_right _ (List.mem_map_of_mem (f := fun t : Label × List RelroItem ↦
    ((Kraken.label! t.1).toBitVec, (t.2.map RelroItem.size).sum)) h)

omit [Kraken.Labels] in
theorem workerTls_mem : workerIdTlsIndexLabel ∈ tlsIndexSyms := by decide +kernel

/-! ## It holds again at a callee -/

/-- `ImageOpen` holds again in memory that agrees on the image's read-only part. -/
theorem ImageOpen.keep {d d' : DataMem} (h : ImageOpen d) (hag : ∀ r ∈ imageRo, Agree d d' r.1 r.2) :
    ImageOpen d' := by
  have hw : ∀ l ∈ tlsIndexSyms, ProverAsm.Runtime.WordAt d (addrOf l + 8#64) 8 0 →
      ProverAsm.Runtime.WordAt d' (addrOf l + 8#64) 8 0 := fun l hl hw ↦
    wordAt_of_agree hw ((hag _ (tls_imageRo hl)).sub (k := 8) (w := 8) (Nat.le_refl 16))
  exact { h with
    commit := { h.commit with word := fun l hl ↦ hw l (commitTls_mem l hl) (h.commit.word l hl) }
    worker := hw _ workerTls_mem h.worker }

/-- **`ProveStatics` holds again at a callee** at `m'` with `S'` bytes of stack, all on the caller's, for a pool of the
same dispatcher, in memory that agrees on `proveRo`. -/
theorem ProveStatics.keep {E E' : PoolEnv} {S S' : Nat} {m m' : MachineData} (h : ProveStatics E S m)
    (hon : ∀ cell tb off, E.On cell tb off → E'.On cell tb off)
    (hst : ∀ p, scratchRet m' S' p → scratchRet m S p)
    (hro : ∀ p, InRegions proveRo p → m'.dmem.get? p = m.dmem.get? p) : ProveStatics E' S' m' := by
  obtain ⟨-, htb, hoff⟩ := hon E.cell E.tb E.sc.off ⟨rfl, rfl, rfl⟩
  have hag : ∀ r ∈ imageRo, Agree m.dmem m'.dmem r.1 r.2 := fun r hr ↦
    agree_of_mem hro (fun _ ⟨r, hr, hq⟩ ↦ ⟨r, List.mem_append_right _ hr, hq⟩) hr
  refine ⟨imageData_of_agree h.data fun r hr ↦ hag r ?_, fun r hr ↦ ⟨fun i hi ↦ ?_, (h.place r hr).2⟩, h.sections,
    fun r hr p hp hs ↦ h.offStack r hr p hp (hst p hs), ?_, ?_, ?_, h.more.keep hag⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ (List.mem_append_right _ hr)
    · exact List.mem_append_right _ hr
  · rw [hro _ ⟨r, hr, ProverAsm.Runtime.inRange_add hi⟩]
    exact (h.place r hr).1 i hi
  · rw [htb]
    exact h.inTask
  · rw [htb]
    exact h.inTaskGot
  · rw [hoff]
    exact h.dtp

/-! ## It holds at an entry -/

/-- **`ProveStatics` at a call of an entry**, for a pool on the entry's dispatcher, from the entry's premises
(`EntryImg`, `ImageData`), `SCRATCH` at the linked offset, and the open facts. -/
theorem proveStatics_of_entry {tb cell buf : BitVec 64} {off stackSize unit cap : Nat} {L : ScratchList}
    {M Lv R : BitVec 64 → Prop} {σ : RtState} {m : MachineData} {E : PoolEnv}
    (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m) (hD : ImageData m) (hO : ImageOpen m.dmem)
    (hon : E.On cell tb off) (hoff : off = hostScratchOff) : ProveStatics E stackSize m := by
  obtain ⟨⟨hS, hobj, -⟩, hSt, -, hM, -⟩ := hE
  obtain ⟨-, htb, hso⟩ := hon
  have hin := inTask_not_image hSt hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, htls⟩ := hSt
  have hself : InRange (tb + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := by
    unfold InRange
    rw [BitVec.sub_self]
    exact Nat.one_pos
  refine ⟨hD, fun r hr ↦ ?_, hS.2, fun r hr p hp hs ↦ ?_, ?_, ?_, scratchDtpoff_of_host (hso.trans hoff), hO⟩
  · obtain ⟨h1, h2, h3, -⟩ := hS.1 r (roHost_mem (proveRo_host r hr).2)
    exact ⟨h1, h2, h3⟩
  · exact hobj p ⟨r, roHost_mem (proveRo_host r hr).2, hp⟩ (.inr (.inr (.inr hs)))
  · rw [htb]
    exact fun r hr hp ↦ hin ⟨r, hr, hp⟩
  · rw [htb]
    exact (hM _ (htls _ (.inr (.inr (.inl hself))))).2.1

/-! ## What the fragments take of it -/

section
variable {E : PoolEnv} {S : Nat} {m : MachineData}

/-- `place`, of the image's read-only part. -/
private theorem ProveStatics.placeRo (h : ProveStatics E S m) {r : BitVec 64 × Nat} (hr : r ∈ imageRo) :
    Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ GotApart r.1 r.2 :=
  h.place r (List.mem_append_right _ hr)

/-- A `tls_index` of the image is in place once its offset word is `0`. -/
private theorem ProveStatics.tlsAt (h : ProveStatics E S m) {l : Label} (hl : l ∈ tlsIndexSyms)
    (hw : ProverAsm.Runtime.WordAt m.dmem (addrOf l + 8#64) 8 0) : TlsIndexAt m.dmem (addrOf l) :=
  ⟨(h.placeRo (tls_imageRo hl)).1, (h.placeRo (tls_imageRo hl)).2.1, hw⟩

/-- **The `tls_index`es of `IN_TASK`, `SCRATCH` and `WORKER_ID` are in place.** -/
theorem ProveStatics.tlsIndex (h : ProveStatics E S m) : TlsIndexAt m.dmem (addrOf inTaskTlsIndexLabel) ∧
    TlsIndexAt m.dmem (addrOf scratchTlsIndexLabel) ∧ TlsIndexAt m.dmem (addrOf workerIdTlsIndexLabel) :=
  ⟨h.tlsAt (commitTls_mem _ List.mem_cons_self) (h.more.commit.word _ List.mem_cons_self),
    h.tlsAt (commitTls_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (h.more.commit.word _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    h.tlsAt workerTls_mem h.more.worker⟩

/-- **A relative jump table of the image**, as the contracts ask it (`RelJtAt`). -/
theorem ProveStatics.relJt (h : ProveStatics E S m) {l : Label} {ls : List Label}
    (hl : (l, ls.map RelroItem.rel32) ∈ proverRelro) : ProverX64V3Clmul.Shim.RelJtAt m.dmem l ls := by
  obtain ⟨hm, hn, -⟩ := h.placeRo (relro_imageRo hl)
  rw [rel32_size ls] at hm hn
  refine ⟨hm, hn, fun j hj ↦ ⟨(addrOf ls[j] - addrOf l).setWidth 32, fun i hi ↦ ?_, ?_⟩⟩
  · have hi' : i < 4 := by rwa [List.length_map, List.length_range] at hi
    have hb := ProverAsm.Runtime.WordAt.byte (rel32_word (h.data.2 _ hl) hj) hi'
    rw [List.getElem_map, List.getElem_range, toUInt8_mod]
    exact hb
  · have hn' : ((addrOf ls[j] - addrOf l).setWidth 32).signExtend 64 = addrOf ls[j] - addrOf l :=
      h.more.near.jt hl _ (List.getElem_mem hj)
    show addrOf l + ((addrOf ls[j] - addrOf l).setWidth 32).signExtend 64 = addrOf ls[j]
    rw [hn', BitVec.add_comm]
    exact BitVec.sub_add_cancel _ _

omit [Kraken.Labels] in
private theorem getD_lt {ls : List Label} {i : Nat} (h : i < ls.length) : ls.getD i "" = ls[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- **A relative jump table's bytes**: byte `n` is byte `n % 4` of entry `n / 4`'s offset. -/
theorem jtBytes {d : DataMem} {l : Label} {ls : List Label} (h : RelroAt d (l, ls.map RelroItem.rel32)) :
    BytesAt d (addrOf l) ((List.range (4 * ls.length)).map fun n ↦
      (((addrOf (ls.getD (n / 4) "") - addrOf l).setWidth 32).toNat / 256 ^ (n % 4) % 256).toUInt8) := by
  intro n hn
  have hn' : n < 4 * ls.length := by rwa [List.length_map, List.length_range] at hn
  have hj : n / 4 < ls.length := by omega
  have hb := ProverAsm.Runtime.WordAt.byte (rel32_word h hj) (Nat.mod_lt n (by decide : 0 < 4))
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at hb
  rw [List.getElem_map, List.getElem_range, toUInt8_mod, hb, getD_lt hj]

/-- An entry's offset sign-extends to its target's distance from the table. -/
private theorem jtElf (h : RelroNear) {l : Label} {ls : List Label} (hl : (l, ls.map RelroItem.rel32) ∈ proverRelro)
    {i : Nat} (hi : i < ls.length) :
    addrOf l + ((addrOf (ls.getD i "") - addrOf l).setWidth 32).signExtend 64 = addrOf (ls.getD i "") := by
  rw [getD_lt hi]
  have hn : ((addrOf ls[i] - addrOf l).setWidth 32).signExtend 64 = addrOf ls[i] - addrOf l :=
    h.jt hl _ (List.getElem_mem hi)
  rw [hn, BitVec.add_comm]
  exact BitVec.sub_add_cancel _ _

omit [Kraken.Labels] in
private theorem gathered_relro : (".LJTI627_0", gatheredArms.map RelroItem.rel32) ∈ proverRelro :=
  mem_relro (i := 0) (j := 24) (L := proverRelro0) rfl rfl

omit [Kraken.Labels] in
private theorem valueColumn_relro :
    (ProverAsm.Bus.X64.LayoutTables.valueColumnJtLabel, valueColumnArms.map RelroItem.rel32) ∈ proverRelro :=
  mem_relro (i := 0) (j := 3) (L := proverRelro0) rfl rfl

/-- **`push_terms`' jump table** (`BalancePre`). -/
theorem ProveStatics.pushTerms (h : ProveStatics E S m) :
    ProverX64V3Clmul.Shim.RelJtAt m.dmem ProverAsm.Contract.Bus.pushTermsJT ProverAsm.Contract.Bus.pushTermsArms :=
  h.relJt (mem_relro (i := 0) (j := 15) (L := proverRelro0) rfl rfl)

/-- **The gathered passes' jump table** (`CommitEntry`): its bytes and its targets. -/
theorem ProveStatics.gathered (h : ProveStatics E S m) :
    BytesAt m.dmem (addrOf gatheredJt.1) gatheredJt.2 ∧ GatheredJtElf :=
  ⟨jtBytes (h.data.2 _ gathered_relro), fun _ hi ↦ jtElf h.more.near gathered_relro hi⟩

/-- **`value_column`'s jump table** (`LayoutOfImage`): its bytes and its targets. -/
theorem ProveStatics.valueColumn (h : ProveStatics E S m) :
    (∀ t ∈ valueColumnRodata, BytesAt m.dmem (addrOf t.1) t.2) ∧ ValueColumnJtElf :=
  ⟨fun t ht ↦ by
    rw [valueColumnRodata, List.mem_singleton] at ht
    subst ht
    exact jtBytes (h.data.2 _ valueColumn_relro), fun _ hi ↦ jtElf h.more.near valueColumn_relro hi⟩

/-! ## The read-only clauses of a call that `prove_execution` makes -/

/-- **A callee's read-only regions `ro`**, some of `proveRo`, its writable ones `rw`: `RegionsRo`, and the workers'
scratches and the pool are apart from `ro`. The caller gives: the data none of the runtime's or the pool's
(`ProveState`), its writable regions as `Regions`, and no byte of the data in them or in what a dispatch writes
(`Form.Reads.frameOff`). `hpos`: each writable region holds a byte, because `RegionsRo` places a region of no byte too,
which no clause on bytes gives. No call of `prove_execution` has an empty one: a `Vec` without a block adds no region, a
live block holds a byte (`LiveMapped`), and each table of the sumcheck has a product. -/
theorem ProveStatics.ro (h : ProveStatics E S m) {σ : RtState} {rw ro : List (BitVec 64 × Nat)}
    (hsafe : RodataSafe σ E.pool E.wp E.T m.dmem proveRo) (hreg : Regions σ m S rw)
    (hrw : ∀ p, InRegions proveRo p → ¬ InRegions rw p)
    (hpos : ∀ r ∈ rw, 0 < r.2)
    (hwr : ∀ p, InRegions proveRo p → ¬ E.Writes m.dmem p)
    (hro : ∀ r ∈ ro, r ∈ proveRo) :
    RegionsRo σ m S rw ro ∧ RegionsApart (E.sc.regions E.T) ro ∧ RodataSafe σ E.pool E.wp E.T m.dmem ro := by
  refine ⟨⟨hreg, fun t ht ↦ ?_, fun t ht r hr ↦ ?_⟩, fun p hp ⟨t, ht, hin⟩ ↦
    hwr p ⟨t, hro t ht, hin⟩ (.inr (.inr (.inr (.inl hp)))), fun t ht ↦ hsafe t (hro t ht)⟩
  · obtain ⟨-, hnw, hgot⟩ := h.place t (hro t ht)
    exact ⟨⟨hnw, ProverX64V3Clmul.Trace.apart_symm (ProverX64V3Clmul.Trace.apart_of_not_inRange
      (Nat.succ_pos _) (proveRo_host t (hro t ht)).1 fun i hi ↦
        h.offStack t (hro t ht) _ (ProverAsm.Runtime.inRange_add hi))⟩,
      fun i hi ↦ ((hsafe t (hro t ht)).2 i hi).1, hgot⟩
  · exact ProverX64V3Clmul.Trace.apart_symm (ProverX64V3Clmul.Trace.apart_of_not_inRange (hpos r hr)
      (proveRo_host t (hro t ht)).1 fun i hi hin ↦
        hrw _ ⟨t, hro t ht, ProverAsm.Runtime.inRange_add hi⟩ ⟨r, hr, hin⟩)

/-- `table_sumcheck::prove`'s read-only regions (`TablePre`): the `tls_index`, the round constants, the
vtables of its jobs and of `fill_eq_table`'s. -/
abbrev tableCallRo : List (BitVec 64 × Nat) :=
  tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
    (TranscriptTier.rcAddr, TranscriptTier.rcSize) ::
      vtableRegions (dispatchVtables (ProverAsm.Statement.Bus.X64.tableVtables ++ fillEqVtables))

private theorem tableRodata_sub : ∀ t ∈ ProverAsm.Statement.Bus.tableRodata, t ∈ proveTables := fun _ ht ↦
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ht))

private theorem tableVtables_sub :
    ∀ v ∈ ProverAsm.Statement.Bus.X64.tableVtables ++ fillEqVtables, v ∈ proveVtables := fun _ hv ↦ by
  unfold proveVtables
  rcases List.mem_append.mp hv with hv | hv
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hv)))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hv))))))

/-- The table sumcheck's tables and `tableCallRo` are some of `proveRo`. -/
theorem tableCall_sub :
    ∀ r ∈ tableRegions ProverAsm.Statement.Bus.tableRodata ++ tableCallRo, r ∈ proveRo := by
  intro r hr
  unfold proveRo
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem
        (f := fun t : Label × List UInt8 ↦ ((Kraken.label! t.1).toBitVec, t.2.length)) (tableRodata_sub t ht)))))))
  · rcases List.mem_append.mp hr with hr | hr
    · rw [List.mem_singleton.mp hr]
      exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_cons_of_mem _ List.mem_cons_self)))
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
            (f := fun v : Label × Nat ↦ (addrOf v.1, v.2)) (List.mem_map_of_mem
              (f := fun v : Label × Label ↦ (v.1, vtableCall + 8)) (tableVtables_sub x hx))))))))

/-- **`TablePre`'s read-only clauses at `prove_execution`'s call**, `rw` the regions the call reads or writes and
`IN_TASK`'s byte: the tables in place and apart from `rw` (`RodataPre`), the data none of the runtime's or the pool's,
`RegionsRo`, `ScratchPre`. Beside what `ProveStatics.ro` takes: the tables (`ProveFrame`), and the scratches apart from
`rw` (`PoolEnv.Off`). -/
theorem ProveStatics.tableCall (h : ProveStatics E S m) {σ : RtState} {rw : List (BitVec 64 × Nat)}
    (htab : TablesAt m S proveTables) (hsafe : RodataSafe σ E.pool E.wp E.T m.dmem proveRo)
    (hreg : Regions σ m S rw) (hrw : ∀ p, InRegions proveRo p → ¬ InRegions rw p)
    (hpos : ∀ r ∈ rw, 0 < r.2)
    (hwr : ∀ p, InRegions proveRo p → ¬ E.Writes m.dmem p) (hsc : RegionsApart (E.sc.regions E.T) rw) :
    ProverAsm.Statement.Bus.X64.RodataPre S ProverAsm.Statement.Bus.tableRodata rw m ∧
      RodataSafe σ E.pool E.wp E.T m.dmem (tableRegions ProverAsm.Statement.Bus.tableRodata ++
        (ProverAsm.Statement.Bus.X64.busShared ++
          vtableRegions (dispatchVtables (ProverAsm.Statement.Bus.X64.tableVtables ++ fillEqVtables))) ++
        tlsIndexRegions [addrOf inTaskTlsIndexLabel]) ∧
      RegionsRo σ m S rw tableCallRo ∧
      ScratchPre E.T E.sc (rw ++ tableCallRo ++ tableRegions ProverAsm.Statement.Bus.tableRodata) := by
  have hsub := tableCall_sub
  obtain ⟨-, hs1, -⟩ := h.ro hsafe hreg hrw hpos hwr hsub
  obtain ⟨hro, -, -⟩ := h.ro hsafe hreg hrw hpos hwr fun r hr ↦ hsub r (List.mem_append_right _ hr)
  refine ⟨⟨fun t ht ↦ htab t (tableRodata_sub t ht), fun p ⟨t, ht, hp⟩ ↦
    hrw p ⟨t, hsub t (List.mem_append_left _ ht), hp⟩⟩, fun r hr ↦ hsafe r ?_, hro, fun p hp ⟨r, hr, hin⟩ ↦ ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact hsub r (List.mem_append_left _ hr)
      · rcases List.mem_append.mp hr with hr | hr
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))
        · exact hsub r (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ hr)))
    · exact hsub r (List.mem_append_right _ (List.mem_append_left _ hr))
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact hsc p hp ⟨r, hr, hin⟩
      · exact hs1 p hp ⟨r, List.mem_append_right _ hr, hin⟩
    · exact hs1 p hp ⟨r, List.mem_append_left _ hr, hin⟩

end

end

#guard_axioms ProveStatics.keep
#guard_axioms ProveStatics.tableCall
#guard_axioms proveStatics_of_entry
#guard_axioms ProveStatics.gathered
#guard_axioms ProveStatics.valueColumn

end ProverAsm.Contract.Prove
