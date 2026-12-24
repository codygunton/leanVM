module

public import ProverAsm.Contract.Prove.Env
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.Hole
public import ProverX64V3Clmul.Runtime.Join
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Contract.Commit.Layout

/-!
# `prove_execution`'s environment across a call and a change of memory

`ProveFrame` is stack-relative and reads only read-only data; `ProveState` reads the pool's memory,
`IN_TASK`, `TABLES` and its buffers, and the read-only data (`proveRo`). These are their frame lemmas,
for the fragments and the callees of `cpu::prove` and `prove_execution`:

* `ProveFrame.callee`: a callee entered `n` bytes further down the stack with `Sc + n ≤ S` bytes of
  its own, its RSP `8` modulo `16`, in memory that keeps the read-only data (`proveRo`), has
  `ProveFrame Sc`.
* `ProveState.frame`, `ProveStateUninit.frame`: memory that keeps the bytes each reads
  (`ProveStateReads`, `ProveUninitReads`) and the mapped bytes mapped, the hole left alone
  (`HoleKept`), and a runtime that keeps the live blocks holding a read byte (and the scratches'
  lines), whose new blocks are apart from the read-only data, owning no read byte it did not own
  or that was unmapped, keep them.
* `EnvApart.of_grown`, `EnvApart.callee`: the bytes the environment reads stay off a stack and
  objects across a call that reads only what was read or the runtime's (`EnvGrown`), and for a
  callee.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64

@[expose] public section

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
private theorem inR {a : BitVec 64} {n i : Nat} (h : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [ProverAsm.Bus.X64.LayoutTables.add_ofNat_sub]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

omit [Kraken.Labels] in
private theorem inR_off {a : BitVec 64} {n o i : Nat} (h : o + i < n) :
    InRange a n (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inR h

omit [Kraken.Labels] in
/-- Bytes `o + i` of a region of `R` in memory that agrees on `R`. -/
private theorem agree_off {R : List (BitVec 64 × Nat)} {d d' : DataMem}
    (h : ∀ p, InRegions R p → d'.get? p = d.get? p) {a : BitVec 64} {n : Nat} (hr : (a, n) ∈ R)
    {o k : Nat} (hok : o + k ≤ n) :
    ∀ i < k, d'.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
  fun _ hi ↦ h _ ⟨_, hr, inR_off (by omega)⟩

omit [Kraken.Labels] in
private theorem agree_at {R : List (BitVec 64 × Nat)} {d d' : DataMem}
    (h : ∀ p, InRegions R p → d'.get? p = d.get? p) {a : BitVec 64} {n : Nat} (hr : (a, n) ∈ R) :
    ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) :=
  fun _ hi ↦ h _ ⟨_, hr, inR hi⟩

omit [Kraken.Labels] in
private theorem vtableSlotAt_agree {d d' : DataMem} {vt : BitVec 64} {o : Nat} {e : Int64}
    (h : VtableSlotAt d vt o e)
    (hb : ∀ i < 8, d'.get? (vt + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (vt + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) : VtableSlotAt d' vt o e :=
  ⟨h.1.of_agree hb, h.2⟩

/-! ### The regions of `proveRo` -/

private theorem mem_tables {r : BitVec 64 × Nat} (h : r ∈ tableRegions proveTables) : r ∈ proveRo :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h))))

private theorem mem_vtables {r : BitVec 64 × Nat} (h : r ∈ vtableRegions (dispatchVtables proveVtables)) :
    r ∈ proveRo :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ h))))

private theorem mem_tableVtables {v : TableVtable} (hv : v ∈ tableVtables) : (addrOf v.vtable, 56) ∈ proveRo := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨(v.vtable, 56), List.mem_map.mpr ⟨v.vtable, ?_, rfl⟩, rfl⟩))))
  simp only [tableVtables, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [arithVtable, setVtable, derefVtable, jumpVtable,
    keccakVtable]

private theorem mem_consts {r : BitVec 64 × Nat}
    (h : r ∈ [(addrOf gPowInitVtableLabel, 40), (addrOf claimOnceVtableLabel, 40),
      (addrOf TranscriptTier.grindVtableLabel, 48),
      (TranscriptTier.panicCountAddr, 8), (TranscriptTier.rcAddr, TranscriptTier.rcSize),
      (addrOf gPowersConst, 16), (addrOf gPowTablesLabel, 56)]) : r ∈ proveRo :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

private theorem mem_tls {r : BitVec 64 × Nat}
    (h : r ∈ tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]) : r ∈ proveRo :=
  List.mem_append_right _ h

omit [Kraken.Labels] in
private theorem rcBytes_length : ProverAsm.Statement.Keccak.rcBytes.length = 192 := by
  have hw : ∀ w, (LeanVM.Protocol.KeccakHash.wordBytes w).length = 8 := fun w ↦ by
    simp [LeanVM.Protocol.KeccakHash.wordBytes]
  rw [ProverAsm.Statement.Keccak.rcBytes, List.length_flatMap]
  simp only [hw]
  rfl

/-! ### `ProveFrame` for a callee -/

/-- **`ProveFrame` for a callee**: entered `n` bytes below the caller's RSP (the return address and
the caller's pushes and frame), with `Sc + n ≤ S`, its RSP `8` modulo `16`, in memory that keeps the
read-only data (`proveRo`). -/
theorem ProveFrame.callee {S Sc n : Nat} {m d : MachineData} (h : ProveFrame S m)
    (hS : S ≤ (rspOf m).toNat) (hn : Sc + n ≤ S) (hrsp : rspOf d = rspOf m - BitVec.ofNat 64 n)
    (h16 : (rspOf d).toNat % 16 = 8)
    (ro : ∀ p, InRegions proveRo p → d.dmem.get? p = m.dmem.get? p) : ProveFrame Sc d := by
  obtain ⟨-, hmi, hwi, ⟨hmw, hnw, hww⟩, ht, hv, htv, hgi, hco, hgr, hrc, hgc, hgca, hgt, hpc⟩ := h
  have tlsIn : ((addrOf inTaskTlsIndexLabel, 16) : BitVec 64 × Nat) ∈ proveRo := mem_tls (by simp [tlsIndexRegions])
  have tlsW : ((addrOf workerIdTlsIndexLabel, 16) : BitVec 64 × Nat) ∈ proveRo :=
    mem_tls (by simp [tlsIndexRegions])
  have offStack : ∀ {a : BitVec 64} {k : Nat}, OffStack m S a k → OffStack d Sc a k := fun ⟨hw, hap⟩ ↦ by
    refine ⟨hw, ?_⟩
    have h1 : (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - n :=
      ProverAsm.Bus.X64.LayoutTables.rsp_sub (by omega)
    unfold Apart at hap ⊢
    rw [ProverAsm.Bus.X64.LayoutTables.rsp_sub hS] at hap
    rw [hrsp, ProverAsm.Bus.X64.LayoutTables.rsp_sub (by omega), h1]
    omega
  refine ⟨h16, fun i hi ↦ ?_, hwi.of_agree (agree_off ro tlsIn (o := 8) (k := 8) (by decide)),
    ⟨fun i hi ↦ ?_, hnw, hww.of_agree (agree_off ro tlsW (o := 8) (k := 8) (by decide))⟩,
    ProverAsm.Bus.X64.LayoutTables.tablesAt_below ht hS hn hrsp fun t ht' i hi ↦
      agree_at ro (mem_tables (List.mem_map_of_mem ht')) i hi,
    fun v hv' ↦ vtableSlotAt_agree (hv v hv') (agree_off ro (mem_vtables (List.mem_map_of_mem
      (List.mem_map_of_mem hv'))) (o := vtableCall) (k := 8) (by unfold vtableCall; omega)),
    fun v hv' ↦ ?_, vtableSlotAt_agree hgi (agree_off ro (mem_consts (r := (addrOf gPowInitVtableLabel, 40)) (by simp)) (o := 32) (k := 8) (by omega)),
    vtableSlotAt_agree hco (agree_off ro (mem_consts (r := (addrOf claimOnceVtableLabel, 40)) (by simp))
      (o := vtableCallMut) (k := 8) (by unfold vtableCallMut; omega)),
    vtableSlotAt_agree hgr (agree_off ro
      (mem_consts (r := (addrOf TranscriptTier.grindVtableLabel, 48)) (by simp)) (o := vtableCall) (k := 8) (by unfold vtableCall; omega)),
    fun i hi ↦ (agree_at ro (mem_consts (r := (TranscriptTier.rcAddr, TranscriptTier.rcSize)) (by simp)) i (by rw [rcBytes_length] at hi; exact hi)).trans (hrc i hi),
    hgc.of_agree (agree_at ro (mem_consts (r := (addrOf gPowersConst, 16)) (by simp))), hgca, offStack hgt, offStack hpc⟩
  · rw [agree_at ro tlsIn i hi]; exact hmi i hi
  · rw [agree_at ro tlsW i hi]; exact hmw i hi
  · obtain ⟨h1, h2, h3⟩ := htv v hv'
    have hr := mem_tableVtables hv'
    exact ⟨vtableSlotAt_agree h1 (agree_off ro hr (o := tableNCommitted) (k := 8) (by unfold tableNCommitted; omega)),
      vtableSlotAt_agree h2 (agree_off ro hr (o := tablePadding) (k := 8) (by unfold tablePadding; omega)),
      vtableSlotAt_agree h3 (agree_off ro hr (o := tableFill) (k := 8) (by unfold tableFill; omega))⟩

/-! ### `ProveState` across a change of memory -/

/-- `TABLES` in memory that keeps its 56 bytes and its buffers (`gPowBlocks`), for a runtime that
keeps the live blocks holding a byte of the buffers and owns no byte of the 56 it did not own or
that was unmapped. -/
theorem GPowTablesAt.frame {σ σ' : RtState} {d d' : DataMem} (h : GPowTablesAt σ d)
    (hag : ∀ q, (InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks d) q) → d'.get? q = d.get? q)
    (hkeep : ∀ b ∈ σ.live, (∃ q, InRegions (gPowBlocks d) q ∧ InRange b.1 b.2 q) → b ∈ σ'.live)
    (hown : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → σ'.own q → σ.own q ∨ (d.get? q).isNone) :
    GPowTablesAt σ' d' := by
  obtain ⟨hno, hmap, hnw, hal, hst⟩ := h
  have hb : ∀ {o k : Nat}, o + k ≤ 56 → ∀ i < k,
      d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun hok i hi ↦ hag _ (.inl (inR_off (by omega)))
  refine ⟨fun i hi ho ↦ ?_, fun i hi ↦ by rw [hag _ (.inl (inR hi))]; exact hmap i hi, hnw, hal, ?_⟩
  · rcases hown _ (inR hi) ho with h | h
    · exact hno i hi h
    · have := hmap i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      exact absurd this (by decide)
  rcases hst with h3 | ⟨h0, hk⟩
  · exact .inl (h3.of_agree (hb (o := 48) (by omega)))
  refine .inr ⟨h0.of_agree (hb (o := 48) (by omega)), fun k hk2 ↦ ?_⟩
  obtain ⟨buf, cap, hu0, hu1, hu2, hcap, hlv, hks⟩ := hk k hk2
  have hbk : ∀ {o : Nat}, o + 8 ≤ 56 → ∀ i < 8,
      d'.get? (ProverAsm.Statement.Commit.off (addrOf gPowTablesLabel) o + BitVec.ofNat 64 i) =
        d.get? (ProverAsm.Statement.Commit.off (addrOf gPowTablesLabel) o + BitVec.ofNat 64 i) := fun hok ↦ hb hok
  have hblk : ((buf, 8 * cap) : BitVec 64 × Nat) ∈ gPowBlocks d := by
    have hw0 : wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0 := h0.2
    have hwb : wordOf d (ProverAsm.Statement.Commit.off (addrOf gPowTablesLabel) (24 * k + 8)) 8 = buf.toNat :=
      (ProverAsm.Bus.X64.wordAt_of_usizeAt hu1).2
    have hwc : wordOf d (ProverAsm.Statement.Commit.off (addrOf gPowTablesLabel) (24 * k)) 8 = cap :=
      (ProverAsm.Bus.X64.wordAt_of_usizeAt hu0).2
    have htb : TablesBuilt d := hw0
    simp only [gPowBlocks, htb, ↓reduceIte]
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk2, by rw [hwb, hwc, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
  have hlen : ((List.range (2 ^ 16)).map fun i ↦ LeanVM.Parameters.g ^ (2 ^ (16 * k) * i)).length = 2 ^ 16 := by
    simp
  refine ⟨buf, cap, ProverAsm.Bus.X64.UsizeAt.of_eq hu0 (hbk (by omega)), ProverAsm.Bus.X64.UsizeAt.of_eq hu1 (hbk (by omega)),
    ProverAsm.Bus.X64.UsizeAt.of_eq hu2 (hbk (by omega)),
    hcap, hkeep _ hlv ⟨buf, ⟨_, hblk, inRange_self (show 0 < 8 * cap by omega)⟩,
      inRange_self (show 0 < 8 * cap by omega)⟩, hks.1, fun i hi ↦ ?_⟩
  have hi' : i < 8 * cap := by
    rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, hlen] at hi
    omega
  rw [hag _ (.inr ⟨_, hblk, inR hi'⟩)]
  exact hks.2 i hi

/-- **A block apart from the read-only data** (`proveRo`), as `ProveState` asks of a block that
becomes live: apart from each region (`Apart`), and holding none of its bytes (`RodataSafe`'s form,
which needs no `NoWrap`). -/
def RoFresh (b : BitVec 64 × Nat) : Prop :=
  ∀ r ∈ proveRo, Apart r.1 r.2 b.1 b.2 ∧ ∀ i < r.2, ¬ InRange b.1 b.2 (r.1 + BitVec.ofNat 64 i)

/-- What `ProveState` and `ProveStateUninit` share (`IN_TASK`, `TABLES`, the read-only data, the
hole), in memory that keeps the bytes it reads and the workers' array (`PoolMem`). -/
private theorem tail_frame {σ σ' : RtState} {T : Nat} {pool wp tb : BitVec 64} {m m' : MachineData}
    (hin : WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0) (hg : GPowTablesAt σ m.dmem)
    (hrs : RodataSafe σ pool wp T m.dmem proveRo) (hap : ∀ r ∈ proveRo, ∀ b ∈ σ.live, Apart r.1 r.2 b.1 b.2)
    (hhu : HoleUnmapped m.dmem) (hk : Kept m.dmem m'.dmem)
    (hag : ∀ q, (InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨ InRange (addrOf gPowTablesLabel) 56 q ∨
      InRegions (gPowBlocks m.dmem) q ∨ InRange wp (workerBytes * T) q) → m'.dmem.get? q = m.dmem.get? q)
    (hkeep : ∀ b ∈ σ.live, (∃ q, InRegions (gPowBlocks m.dmem) q ∧ InRange b.1 b.2 q) → b ∈ σ'.live)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → RoFresh b)
    (hown : ∀ q, (InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions proveRo q) → σ'.own q →
      σ.own q ∨ (m.dmem.get? q).isNone) (hhole : HoleKept m m') :
    WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧ GPowTablesAt σ' m'.dmem ∧
      RodataSafe σ' pool wp T m'.dmem proveRo ∧ (∀ r ∈ proveRo, ∀ b ∈ σ'.live, Apart r.1 r.2 b.1 b.2) ∧
      HoleUnmapped m'.dmem := by
  refine ⟨hin.of_agree fun i hi ↦ hag _ (.inl (inR hi)),
    GPowTablesAt.frame hg (fun q hq ↦ hag q (.inr (hq.elim .inl fun h ↦ .inr (.inl h)))) hkeep
      fun q hq ↦ hown q (.inl hq),
    fun r hr ↦ ⟨fun i hi ↦ hk _ ((hrs r hr).1 i hi), (hrs r hr).2.1,
      fun i hi ↦ ⟨fun ho ↦ ?_, fun hp ↦ ?_, fun b hb hin ↦ ?_⟩⟩,
    fun r hr b hb ↦ ?_, HoleUnmapped.of_kept hhu hhole⟩
  · have hm := (hrs r hr).1 i hi
    rcases hown _ (.inr ⟨r, hr, inR hi⟩) ho with h | h
    · exact ((hrs r hr).2.2 i hi).1 h
    · rw [Option.isNone_iff_eq_none.mp h] at hm
      exact absurd hm (by decide)
  · exact ((hrs r hr).2.2 i hi).2.1
      ((ProverX64V3Clmul.Runtime.poolMem_congr (fun q hq ↦ hag q (.inr (.inr (.inr hq)))) _).mp hp)
  · by_cases hb' : b ∈ σ.live
    · exact ((hrs r hr).2.2 i hi).2.2 b hb' hin
    · exact (hnew b hb hb' r hr).2 i hi hin
  · by_cases hb' : b ∈ σ.live
    · exact hap r hr b hb'
    · exact (hnew b hb hb' r hr).1

/-- `TABLES`' buffers in memory that keeps `TABLES`' 56 bytes. -/
theorem gPowBlocks_congr {d d' : DataMem}
    (h : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → d'.get? q = d.get? q) : gPowBlocks d' = gPowBlocks d := by
  have hw : ∀ {o n : Nat}, o + n ≤ 56 → wordOf d' (addrOf gPowTablesLabel + BitVec.ofNat 64 o) n =
      wordOf d (addrOf gPowTablesLabel + BitVec.ofNat 64 o) n := fun hon ↦
    ProverAsm.Runtime.wordOf_congr fun i hi ↦ h _ (inR_off (by omega))
  have hb : TablesBuilt d' ↔ TablesBuilt d := by
    unfold TablesBuilt
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, hw (o := 48) (n := 4) (by omega)]
  simp only [gPowBlocks, ProverAsm.Statement.Commit.off]
  by_cases ht : TablesBuilt d
  · simp only [hb.mpr ht, ht, ↓reduceIte]
    refine List.map_congr_left fun k hk ↦ ?_
    rw [List.mem_range] at hk
    rw [hw (o := 24 * k + 8) (n := 8) (by omega), hw (o := 24 * k) (n := 8) (by omega)]
  · simp only [mt hb.mp ht, ht, ↓reduceIte]

/-- **What `ProveState` reads is fixed by those bytes**: in memory that agrees on them, it reads the
same bytes. -/
theorem ProveStateReads.frame {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches} {d d' : DataMem}
    (hag : ∀ q, ProveStateReads T pool wp cell tb sc d q → d'.get? q = d.get? q) (q : BitVec 64) :
    ProveStateReads T pool wp cell tb sc d' q ↔ ProveStateReads T pool wp cell tb sc d q := by
  have harr : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q := fun q hq ↦
    hag q (.inl (.inl (.inl (.inr (.inl hq)))))
  have hg := gPowBlocks_congr (d := d) (d' := d') fun q hq ↦ hag q (.inr (.inr (.inl hq)))
  unfold ProveStateReads PoolReads DispatchReads
  rw [ProverX64V3Clmul.Runtime.poolMem_congr harr q, hg]

/-- What the environment reads is fixed by the bytes `ProveState` reads (`TABLES`' 56 bytes fix
`ProveUninitReads`' buffers). -/
theorem EnvReads.frame_state {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches} {d d' : DataMem}
    (hag : ∀ q, ProveStateReads T pool wp cell tb sc d q → d'.get? q = d.get? q) (q : BitVec 64) :
    EnvReads T pool wp cell tb sc d' q ↔ EnvReads T pool wp cell tb sc d q := by
  have hg := gPowBlocks_congr (d := d) (d' := d') fun q hq ↦ hag q (.inr (.inr (.inl hq)))
  unfold EnvReads ProveUninitReads
  rw [ProveStateReads.frame hag q, hg]

/-- **`ProveState` across a change of memory** that keeps the bytes it reads (`ProveStateReads`) and
the mapped bytes mapped, leaves the hole alone, to a runtime that keeps the live blocks holding a
byte it reads and the scratches' lines, whose new blocks are apart from the read-only data, and
that owns no byte it reads that it did not own or that was unmapped. -/
theorem ProveState.frame {σ σ' : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
    {m m' : MachineData} (h : ProveState σ T pool wp cell tb sc m) (hk : Kept m.dmem m'.dmem)
    (hag : ∀ q, ProveStateReads T pool wp cell tb sc m.dmem q → m'.dmem.get? q = m.dmem.get? q)
    (hkeep : ∀ b ∈ σ.live, ((∃ q, ProveStateReads T pool wp cell tb sc m.dmem q ∧ InRange b.1 b.2 q) ∨
      b ∈ sc.blocks T) → b ∈ σ'.live)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → RoFresh b)
    (hown : ∀ q, ProveStateReads T pool wp cell tb sc m.dmem q → σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone)
    (hhole : HoleKept m m') :
    ProveState σ' T pool wp cell tb sc m' := by
  obtain ⟨htb, hpr, hin, hg, hrs, hap, hhu, hmap⟩ := h
  obtain ⟨hin', hg', hrs', hap', hhu'⟩ := tail_frame hin hg hrs hap hhu hk (fun q hq ↦ hag q (by
    rcases hq with h | h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inl (.inl (.inl (.inr (.inl h))))))
    (fun b hb ⟨q, hq, hin⟩ ↦ hkeep b hb (.inl ⟨q, .inr (.inr (.inr (.inl hq))), hin⟩)) hnew
    (fun q hq ↦ hown q (hq.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inr (.inr (.inr h)))))
    hhole
  exact ⟨htb, PoolReady.of_agree_lines hpr hk (fun q hq _ ↦ hag q (.inl hq))
      (fun i hi _ hb ↦ hkeep _ hb (.inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))
      (fun b hb ⟨q, hin, hq⟩ ↦ hkeep b hb (.inl ⟨q, .inl (.inl (.inl hq)), hin⟩))
      (fun q hq ho ↦ hown q (.inl (hq.elim (fun h ↦ .inl (.inl h)) .inr)) ho),
    hin', hg', hrs', hap', hhu', fun q hq ↦ hk _ (hmap q ((EnvReads.frame_state hag q).mp hq))⟩

/-- **`ProveStateUninit` across a change of memory** that keeps the bytes it reads
(`ProveUninitReads`) and the workers' array at `wp` (`RodataSafe`'s `PoolMem`) and the mapped bytes
mapped, leaves the hole alone, to a runtime that keeps the live blocks holding a byte it reads,
whose new blocks are apart from the read-only data, and that owns no byte it reads that it did not
own or that was unmapped, at a call whose stack and return address (`scratchRet m' S'`) are the
caller's. -/
theorem ProveStateUninit.frame {S S' : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb : BitVec 64}
    {sc : Scratches} {m m' : MachineData} (h : ProveStateUninit S σ T pool wp tb sc m)
    (hk : Kept m.dmem m'.dmem)
    (hag : ∀ q, ProveUninitReads tb m.dmem q → m'.dmem.get? q = m.dmem.get? q)
    (harr : ∀ q, InRange wp (workerBytes * T) q → m'.dmem.get? q = m.dmem.get? q)
    (hscr : ∀ p, scratchRet m' S' p → scratchRet m S p)
    (hkeep : ∀ b ∈ σ.live, (∃ q, ProveUninitReads tb m.dmem q ∧ InRange b.1 b.2 q) → b ∈ σ'.live)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → RoFresh b)
    (hown : ∀ q, ProveUninitReads tb m.dmem q → σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone)
    (hhole : HoleKept m m') :
    ProveStateUninit S' σ' T pool wp tb sc m' := by
  obtain ⟨htb, htopo, ⟨s, hs, hs0⟩, hnp, hpm, hpnw, hpsr, hgot, hin, hg, hrs, hap, hhu⟩ := h
  obtain ⟨hin', hg', hrs', hap', hhu'⟩ := tail_frame hin hg hrs hap hhu hk (fun q hq ↦ by
    rcases hq with h | h | h | h
    · exact hag q (.inr (.inr (.inr (.inl h))))
    · exact hag q (.inr (.inr (.inr (.inr (.inl h)))))
    · exact hag q (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    · exact harr q h)
    (fun b hb ⟨q, hq, hin⟩ ↦ hkeep b hb ⟨q, .inr (.inr (.inr (.inr (.inr (.inl hq))))), hin⟩) hnew
    (fun q hq ↦ hown q (hq.elim (fun h ↦ .inr (.inr (.inr (.inr (.inl h)))))
      fun h ↦ .inr (.inr (.inr (.inr (.inr (.inr h)))))))
    hhole
  exact ⟨htb, ProverX64V3Clmul.Runtime.TopologyAt.of_agree htopo fun i hi ↦ hag _ (.inl (inR hi)),
    ⟨s, hs.of_agree fun i hi ↦ hag _ (.inr (.inl (inR_off (o := 8) (by omega)))), hs0⟩,
    ProverX64V3Clmul.Runtime.NoPanic.of_agree hnp fun i hi ↦ hag _ (.inr (.inr (.inl (inR hi)))),
    fun i hi ↦ hk _ (hpm i hi), hpnw, fun p hp hr ↦ hpsr p hp (hscr p hr), hgot, hin', hg', hrs', hap', hhu'⟩

/-! ### What `ProveState` reads, and `TOPOLOGY` -/

/-- `ProveState`'s pool has a thread or more. -/
theorem ProveState.one_le {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
    {m : MachineData} (h : ProveState σ T pool wp cell tb sc m) : 1 ≤ T := by
  obtain ⟨-, ⟨htopo, -⟩, -⟩ := h
  obtain ⟨_, _, -, -, -, -, h1⟩ := htopo
  omega

/-- `ProveState`'s `TOPOLOGY` holds `T`. -/
theorem ProveState.topo {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
    {m : MachineData} (h : ProveState σ T pool wp cell tb sc m) : TopologyAt T m.dmem :=
  h.2.1.1

/-- `TOPOLOGY`'s bytes a dispatch reads are among what `ProveState` reads. -/
theorem ProveStateReads.topo {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
    {d : DataMem} {i : Nat} (hi : i < topoBytes) :
    ProveStateReads T pool wp cell tb sc d (addrOf topologyLabel + BitVec.ofNat 64 i) :=
  .inl (.inl (.inr (.inl (inR hi))))

/-- What `ProveStateUninit` reads is fixed by those bytes. -/
theorem ProveUninitReads.frame {tb : BitVec 64} {d d' : DataMem}
    (hag : ∀ q, ProveUninitReads tb d q → d'.get? q = d.get? q) (q : BitVec 64) :
    ProveUninitReads tb d' q ↔ ProveUninitReads tb d q := by
  have hg := gPowBlocks_congr (d := d) (d' := d') fun q hq ↦ hag q (.inr (.inr (.inr (.inr (.inl hq)))))
  unfold ProveUninitReads
  rw [hg]

/-- **What the environment reads is fixed by those bytes** (`EnvReads`). -/
theorem EnvReads.frame {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches} {d d' : DataMem}
    (hag : ∀ q, EnvReads T pool wp cell tb sc d q → d'.get? q = d.get? q) (q : BitVec 64) :
    EnvReads T pool wp cell tb sc d' q ↔ EnvReads T pool wp cell tb sc d q := by
  unfold EnvReads
  rw [ProveStateReads.frame (fun q hq ↦ hag q (.inl hq)) q, ProveUninitReads.frame (fun q hq ↦ hag q (.inr hq)) q]

omit [Kraken.Labels] in
/-- The environment's reads depend on the scratches only through their blocks of thread-local
storage and offset, not their lines. -/
theorem EnvReads.sc_congr [Kraken.Labels] {T : Nat} {pool wp cell tb : BitVec 64} {sc sc' : Scratches}
    (htbs : sc'.tbs = sc.tbs) (hoff : sc'.off = sc.off) {d : DataMem} {q : BitVec 64} :
    EnvReads T pool wp cell tb sc' d q ↔ EnvReads T pool wp cell tb sc d q := by
  unfold EnvReads ProveStateReads
  rw [htbs, hoff]

/-- `EnvApart` in memory that keeps the bytes the environment reads. -/
theorem EnvApart.frame {S : Nat} {rs : List (BitVec 64 × Nat)} {σ : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {m : MachineData} {d d' : DataMem}
    (h : EnvApart S rs σ T pool wp cell tb sc m d)
    (hag : ∀ q, EnvReads T pool wp cell tb sc d q → d'.get? q = d.get? q) :
    EnvApart S rs σ T pool wp cell tb sc m d' := fun q hq ↦
  h q ((EnvReads.frame hag q).mp hq)

/-- **`ProveState` and `EnvApart` across writes off the environment** (a walk's, `memcpy`'s): memory
that keeps every byte none of the runtime's, off the stack and off the objects `rs`, the mapped
bytes mapped and the hole alone, keeps both, the runtime unchanged. -/
theorem ProveState.keep_apart {S : Nat} {rs : List (BitVec 64 × Nat)} {σ : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc sc' : Scratches} {m0 m m' : MachineData}
    (h : ProveState σ T pool wp cell tb sc' m) (hea : EnvApart S rs σ T pool wp cell tb sc m0 m.dmem)
    (htbs : sc'.tbs = sc.tbs) (hoff : sc'.off = sc.off) (hk : Kept m.dmem m'.dmem) (hh : HoleKept m m')
    (hag : ∀ a, ¬ σ.own a → ¬ scratchRet m0 S a → ¬ InRegions rs a → m'.dmem.get? a = m.dmem.get? a) :
    ProveState σ T pool wp cell tb sc' m' ∧ EnvApart S rs σ T pool wp cell tb sc m0 m'.dmem := by
  have hr : ∀ q, EnvReads T pool wp cell tb sc m.dmem q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦
    let ⟨h1, h2, h3⟩ := hea q hq; hag q h1 h2 h3
  refine ⟨ProveState.frame h hk (fun q hq ↦ hr q ((EnvReads.sc_congr htbs hoff).mp (.inl hq)))
    (fun b hb _ ↦ hb) (fun b hb hb' ↦ absurd hb hb') (fun q _ ho ↦ .inl ho) hh, hea.frame hr⟩

/-- **`ProveStateUninit` across writes off the environment**, as `ProveState.keep_apart`, at a call
whose stack is the caller's. -/
theorem ProveStateUninit.keep_apart {S S' S0 : Nat} {rs : List (BitVec 64 × Nat)} {σ : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {m0 m m' : MachineData}
    (h : ProveStateUninit S σ T pool wp tb sc m) (hea : EnvApart S0 rs σ T pool wp cell tb sc m0 m.dmem)
    (hk : Kept m.dmem m'.dmem) (hh : HoleKept m m')
    (hag : ∀ a, ¬ σ.own a → ¬ scratchRet m0 S0 a → ¬ InRegions rs a → m'.dmem.get? a = m.dmem.get? a)
    (hscr : ∀ p, scratchRet m' S' p → scratchRet m S p) :
    ProveStateUninit S' σ T pool wp tb sc m' := by
  have hr : ∀ q, EnvReads T pool wp cell tb sc m.dmem q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦
    let ⟨h1, h2, h3⟩ := hea q hq; hag q h1 h2 h3
  exact ProveStateUninit.frame h hk (fun q hq ↦ hr q (.inr hq))
    (fun q hq ↦ hr q (.inl (.inl (.inl (.inl (.inr (.inl hq))))))) hscr (fun b hb _ ↦ hb)
    (fun b hb hb' ↦ absurd hb hb') (fun q _ ho ↦ .inl ho) hh

/-! ### `EnvApart` across a call and a change of memory -/

/-- **`EnvApart` at a call's return** (`EnvGrown`), for a stack (`m0`'s) and objects that were data
memory and not the runtime's at the call `m1`. -/
theorem EnvApart.of_grown {S : Nat} {rs : List (BitVec 64 × Nat)} {σ σ' : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {m0 m1 : MachineData} {d' : DataMem}
    (h : EnvApart S rs σ T pool wp cell tb sc m0 m1.dmem)
    (hg : EnvGrown σ σ' T pool wp cell tb sc m1 d')
    (hfr : ∀ q, scratchRet m0 S q ∨ InRegions rs q → ¬ σ.own q ∧ (m1.dmem.get? q).isSome) :
    EnvApart S rs σ' T pool wp cell tb sc m0 d' := fun q hq ↦ by
  obtain ⟨hno, hor⟩ := hg q hq
  refine ⟨hno, ?_⟩
  rcases hor with h' | h' | h'
  · exact (h q h').2
  · exact ⟨fun hs ↦ (hfr q (.inl hs)).1 h', fun hr ↦ (hfr q (.inr hr)).1 h'⟩
  · have hn : m1.dmem.get? q = none := Option.isNone_iff_eq_none.mp h'
    refine ⟨fun hs ↦ ?_, fun hr ↦ ?_⟩
    · have := (hfr q (.inl hs)).2
      rw [hn] at this
      cases this
    · have := (hfr q (.inr hr)).2
      rw [hn] at this
      cases this

/-- **`EnvApart` for a callee** entered below the caller's RSP with a stack of its own inside the
caller's, writing objects among the caller's or on the caller's stack. -/
theorem EnvApart.callee {S Sc : Nat} {rs rsc : List (BitVec 64 × Nat)} {σ : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {m d : MachineData} {d0 : DataMem}
    (h : EnvApart S rs σ T pool wp cell tb sc m d0)
    (hscr : ∀ p, scratchRet d Sc p → scratchRet m S p)
    (hrs : ∀ p, InRegions rsc p → scratchRet m S p ∨ InRegions rs p) :
    EnvApart Sc rsc σ T pool wp cell tb sc d d0 := fun q hq ↦
  ⟨(h q hq).1, fun hs ↦ (h q hq).2.1 (hscr q hs),
    fun hr ↦ (hrs q hr).elim (h q hq).2.1 (h q hq).2.2⟩

end

end

end ProverAsm.Contract.Prove
