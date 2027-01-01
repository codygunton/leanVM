module

public import ProverAsm.Contract.Prove.HoldShared
public import ProverAsm.Contract.Prove.HoldStart
import ProverAsm.Heavy

/-!
# The ready state after `start`'s call

`start` writes statics that the ready state names: `KEYS`, what draws them, and `g_pow`'s `TABLES` (`startWrites`). So
the ready state after the call is not the old one with equal bytes. This file builds it from the state that the call
leaves.

- `StartStep`: what the call leaves of the bytes that were the program's, of the live blocks and of the threads.
- `ReadyState.rewrite`: the ready state in a memory that differs in `startWrites`. The values there come from the call:
  `TABLES` at its return (`GPowTablesAt`) and the random statics (`RandomStatics`). No value of `KEYS` is stated.
- **`ReadyCall.start`**: the ready state after the call. `TABLES`' buffers are in its memory, also those that this call
  built and published.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverX64V3Clmul.Hints (tableLabel tableBytes DlogTableAt GPowHdr TableMem)
open ProverX64V3Clmul.Shim.StartK (startWrites keysCell keysRegions)
open LeanVM LeanVM.Prover

@[expose] public section

/-- **What `start`'s call leaves of the program's memory**, from `d` with the runtime at `σ` to `d'` at `σ'`:

- `keep`: a byte of data memory that was not the runtime's is so at the return;
- `same`: it has its value, but in `startWrites`;
- `live`, `new`: the live blocks stay, and each byte of a new one was the runtime's or not data memory;
- `apart`, `threads`: the live blocks are apart and in data memory, and the threads are the same. -/
structure StartStep [Kraken.Labels] (tb : BitVec 64) (σ σ' : RtState) (d d' : DataMem) : Prop where
  keep : ∀ q, (d.get? q).isSome → ¬ σ.own q → (d'.get? q).isSome ∧ ¬ σ'.own q
  same : ∀ q, (d.get? q).isSome → ¬ σ.own q → ¬ InRegions (startWrites tb) q → d'.get? q = d.get? q
  live : ∀ b ∈ σ.live, b ∈ σ'.live
  new : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone
  apart : LiveApart σ' d'
  threads : SameThreads σ σ'

/-- **The memory of the ready state after the call**: the old one and `TABLES`' buffers in `d`. -/
def withTables [Kraken.Labels] (M : BitVec 64 → Prop) (d : DataMem) (p : BitVec 64) : Prop :=
  M p ∨ InRegions (gPowBlocks d) p

end

public section

/-- **A memory put together from two others**: `a` on `P`, nothing on `Q`, else `b`. -/
theorem exists_mem (P Q : BitVec 64 → Prop) (a b : DataMem) : ∃ d : DataMem,
    (∀ q, P q → d.get? q = a.get? q) ∧ (∀ q, ¬ P q → Q q → (d.get? q).isNone) ∧
      ∀ q, ¬ P q → ¬ Q q → d.get? q = b.get? q := by
  classical
  refine ⟨(b.filter fun q _ ↦ decide (¬ P q ∧ ¬ Q q)) ∪ (a.filter fun q _ ↦ decide (P q)), fun q h ↦ ?_,
    fun q h h' ↦ ?_, fun q h h' ↦ ?_⟩ <;>
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_filter']
  · cases ha : a[q]? <;> cases hb : b[q]? <;> simp [h]
  · cases ha : a[q]? <;> cases hb : b[q]? <;> simp [h, h']
  · cases ha : a[q]? <;> cases hb : b[q]? <;> simp [h, h']

section
variable [Kraken.Labels] {σ σ' : RtState} {tb cell : BitVec 64} {off n unit : Nat} {R M : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {m : MachineData} {d d' : DataMem} {t : Option GPowHdr} {q : BitVec 64}

/-- The objects of the image that `start` writes. -/
@[expose] def writtenObjs : List Obj :=
  [.static (gPowTablesLabel, 56), .cell (keysDtpoffLabel, 24), .static (hrkDevice, 8), .static (hrkAvail, 1),
    .static (hrkInsecure, 1), .static (hrkOsFunctions, 8)]

omit [Kraken.Labels] in
theorem written_in : ∀ a ∈ writtenObjs, a.In proveImageAll := by decide +kernel

theorem written_obj (h : InRegions (startWrites tb) q) : ∃ a ∈ writtenObjs, InRange (a.at tb).1 (a.at tb).2 q := by
  obtain ⟨r, hr, hq⟩ := h
  simp only [startWrites, keysRegions, hrkWrites, getrandomStatics, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false] at hr
  rcases hr with rfl | rfl | (rfl | rfl | rfl) | rfl
  · exact ⟨.static (gPowTablesLabel, 56), by simp [writtenObjs], hq⟩
  · exact ⟨.cell (keysDtpoffLabel, 24), by simp [writtenObjs], hq⟩
  · exact ⟨.static (hrkDevice, 8), by simp [writtenObjs], hq⟩
  · exact ⟨.static (hrkAvail, 1), by simp [writtenObjs], hq⟩
  · exact ⟨.static (hrkInsecure, 1), by simp [writtenObjs], hq⟩
  · exact ⟨.static (hrkOsFunctions, 8), by simp [writtenObjs], hq⟩

/-- **Two objects of the image have no byte in common.** -/
theorem objs_off (h : CallImage proveImageAll σ tb off n unit R buf cap m) {a b : Obj} (ha : a.In proveImageAll)
    (hbi : b.In proveImageAll) (hne : a ≠ b) (hq : InRange (a.at tb).1 (a.at tb).2 q) :
    ¬ InRange (b.at tb).1 (b.at tb).2 q := fun hx ↦ by
  have st : ∀ {l : Label × Nat}, l ∈ proveImageAll.statics →
      (addrOf l.1, l.2) ∈ proveImageAll.fixed ++ proveImageAll.writable := fun hl ↦
    List.mem_append_right _ (List.mem_map.mpr ⟨_, hl, rfl⟩)
  have cl : ∀ {l : Label × Nat}, l ∈ proveImageAll.locals → (tb + addrOf l.1, l.2) ∈ proveImageAll.cells tb := fun hl ↦
    List.mem_map.mpr ⟨_, hl, rfl⟩
  cases a with
  | static a =>
    cases b with
    | static b =>
      have hap := h.link.apart a ha b hbi fun e ↦ hne (congrArg _ e)
      exact Fragment.not_apart (h.link.noWrap _ (st ha)) (h.link.noWrap _ (st hbi)) hq hx hap
    | cell b => exact h.held.cellsOff _ (st ha) _ (cl hbi) q hq hx
  | cell a =>
    cases b with
    | static b => exact h.held.cellsOff _ (st hbi) _ (cl ha) q hx hq
    | cell b => exact h.held.cellsApart a ha b hbi (fun e ↦ hne (congrArg _ e)) q hq hx

/-- **Another object of the image has no byte that `start` writes.** -/
theorem off_written (h : CallImage proveImageAll σ tb off n unit R buf cap m) {a : Obj} (ha : a.In proveImageAll)
    (hn : a ∉ writtenObjs) (hq : InRange (a.at tb).1 (a.at tb).2 q) : ¬ InRegions (startWrites tb) q := fun hw ↦ by
  obtain ⟨b, hb, hx⟩ := written_obj hw
  exact objs_off h ha (written_in b hb) (fun e ↦ hn (e ▸ hb)) hq hx

/-- What `start` writes is of the statics that the prover's calls share. -/
theorem written_stat (h : InRegions (startWrites tb) q) : StatByte tb q := by
  obtain ⟨r, hr, hq⟩ := h
  simp only [startWrites, keysRegions, hrkWrites, getrandomStatics, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false] at hr
  have tp : ∀ {r : BitVec 64 × Nat}, r ∈ topoStatics tb → InRange r.1 r.2 q → StatByte tb q := fun hr hx ↦
    .inr (.inr (.inl ⟨_, hr, hx⟩))
  rcases hr with rfl | rfl | (rfl | rfl | rfl) | rfl
  · exact stat_ready (l := (gPowTablesLabel, 56)) (by decide +kernel) hq
  · exact tp (r := (tb + addrOf keysDtpoffLabel, 24)) (by simp [topoStatics]) hq
  · exact stat_ready (l := (hrkDevice, 8)) (by decide +kernel) hq
  · exact stat_ready (l := (hrkAvail, 1)) (by decide +kernel) hq
  · exact stat_ready (l := (hrkInsecure, 1)) (by decide +kernel) hq
  · exact tp (r := (addrOf hrkOsFunctions, 8)) (by simp [topoStatics, hrkOsFunctions]) hq

/-! ## A change of the statics that `start` writes -/

/-- The thread-locals of the dispatcher are none of them. -/
theorem own_off_written (h : CallImage proveImageAll σ tb off n unit R buf cap m)
    (ho : BitVec.ofNat 64 off = addrOf scratchDtpoffLabel)
    (hq : OwnThread tb (tb + addrOf workerIdDtpoffLabel) off q) : ¬ InRegions (startWrites tb) q := by
  rcases hq with hq | hq | hq | hq
  · unfold scratchCell at hq
    rw [ho] at hq
    exact off_written h (a := .cell (scratchDtpoffLabel, scratchCellBytes)) (by decide +kernel) (by decide +kernel) hq
  · exact off_written h (a := .cell (workerIdDtpoffLabel, 8)) (by decide +kernel) (by decide +kernel) hq
  · exact off_written h (a := .cell (inTaskDtpoffLabel, 1)) (by decide +kernel) (by decide +kernel) hq
  · exact off_written h (a := .cell (spawnHooksDtpoffLabel, 16)) (by decide +kernel) (by decide +kernel) hq

/-- **The ready state after a change of `startWrites`**, the runtime's state unchanged. `ht`, `hr`: what `TABLES` and
the
random statics hold now. `hM`: the state's memory has none of the bytes. `hb`: a new buffer of `TABLES` is off it. -/
theorem ReadyState.rewrite {σ0 : RtState} (h : ReadyState σ tb cell off M d)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel)
    (hl : CallImage proveImageAll σ0 tb off n unit R buf cap m) (ho : BitVec.ofNat 64 off = addrOf scratchDtpoffLabel)
    (hk : Kept d d')
    (hla : LiveApart σ d') (hs : ∀ q, ¬ InRegions (startWrites tb) q → d'.get? q = d.get? q)
    (hM : ∀ p, M p → ¬ InRegions (startWrites tb) p) (ht : GPowTablesAt σ d') (hr : RandomStatics d')
    (hb : ∀ p, M p → InRegions (gPowBlocks d') p → InRegions (gPowBlocks d) p) :
    ReadyState σ tb cell off (withTables M d') d' := by
  subst hcw
  have hMs : ∀ p, M p → d'.get? p = d.get? p := fun p hp ↦ hs p (hM p hp)
  have hth : ∀ p, OwnThread tb (tb + addrOf workerIdDtpoffLabel) off p → d'.get? p = d.get? p := fun p hp ↦
    hs p (own_off_written hl ho hp)
  have st : ∀ (l : Label × Nat), (Obj.static l).In proveImageAll → Obj.static l ∉ writtenObjs →
      ∀ q, InRange (addrOf l.1) l.2 q → d'.get? q = d.get? q := fun l h1 h2 q hq ↦
    hs q (off_written hl (a := .static l) h1 h2 hq)
  have htop := st (topologyLabel, 24) (by decide +kernel) (by decide +kernel)
  have hpl := st (poolLabel, 16) (by decide +kernel) (by decide +kernel)
  have hpn := st (globalPanicCountLabel, 8) (by decide +kernel) (by decide +kernel)
  have hen := st (envLockLabel, 12) (by decide +kernel) (by decide +kernel)
  have hmi := st (minStackDlsymLabel, 8) (by decide +kernel) (by decide +kernel)
  have hsp := st (spawnMinLabel, 8) (by decide +kernel) (by decide +kernel)
  have hstill : ∀ p, M p → ¬ Still tb d p → ¬ Still tb d' p := fun p hp hn hx ↦ hn (hx.imp_left (hb p hp))
  refine {
    topology := ?_
    pool := ?_
    starts := ⟨fun l hl i hi ↦ hk _ (h.starts.mapped l hl i hi), h.starts.noWrap, h.starts.off⟩
    tables := ht
    tablesMem := fun p hp ↦ .inr hp
    panic := h.panic.of_agree fun i hi ↦ hpn _ (inRange_add hi)
    env := h.env.of_agree fun i hi ↦ hen _ (inRange_add (Nat.lt_of_lt_of_le hi (by decide)))
    random := hr
    inTask := h.inTask.of_agree fun i hi ↦ hth _ (.inr (.inr (.inl (inRange_add hi))))
    thread := fun p hp ↦ .inl (h.thread p hp) }
  · rcases h.topology with h | ⟨T, hT, h⟩
    · refine .inl (h.of_agree fun i hi ↦ ?_)
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact htop _ (inRange_add (show 16 + i < 24 by omega))
    · exact .inr ⟨T, hT, ProverX64V3Clmul.Runtime.TopologyAt.of_agree h fun i hi ↦
        htop _ (inRange_add (Nat.lt_of_lt_of_le hi (by decide)))⟩
  rcases h.pool with hp | ⟨T, pool, wp, sc, htb, hoff, hp, hpl', hin'⟩
  · -- the pool before its first use
    left
    obtain ⟨h1, h2, h3, ⟨b, hb', h4⟩, h5⟩ := hp.std
    have hhook : ∀ i < 16, d'.get? (spawnHooksCell tb + BitVec.ofNat 64 i) =
        d.get? (spawnHooksCell tb + BitVec.ofNat 64 i) := fun _ hi ↦ hth _ (.inr (.inr (.inr (inRange_add hi))))
    have hmin : ∀ i < 8, d'.get? (addrOf minStackDlsymLabel + BitVec.ofNat 64 i) =
        d.get? (addrOf minStackDlsymLabel + BitVec.ofNat 64 i) := fun i hi ↦ hmi _ (inRange_add hi)
    have hspn : ∀ i < 8, d'.get? (addrOf spawnMinLabel + BitVec.ofNat 64 i) =
        d.get? (addrOf spawnMinLabel + BitVec.ofNat 64 i) := fun i hi ↦ hsp _ (inRange_add hi)
    refine {
      once := hp.once.of_agree fun i hi ↦ ?_
      std := ⟨h1.of_agree fun i hi ↦ hen _ (inRange_add (Nat.lt_of_lt_of_le hi (by decide))),
        h2.imp (fun h ↦ h.of_agree hmin) fun h ↦ h.imp (fun h ↦ h.of_agree hmin) fun h ↦ h.of_agree hmin,
        h3.of_agree fun i hi ↦ hhook i (by omega), ⟨b, hb', h4.of_agree fun i hi ↦ ?_⟩,
        h5.imp (fun h ↦ h.of_agree hspn) fun h ↦ h.of_agree hspn⟩
      worker := hp.worker.of_agree fun i hi ↦ hth _ (.inr (.inl (inRange_add hi)))
      threads := hp.threads
      scratch := ?_ }
    · rw [ProverAsm.Runtime.add_ofNat_add]
      exact hpl _ (inRange_add (show 8 + i < 16 by omega))
    · rw [ProverAsm.Runtime.add_ofNat_add]
      exact hhook _ (by omega)
    · obtain ⟨line, hls, hline⟩ := hp.scratch
      refine ⟨line, fun i hi ↦ ?_, fun p hp ↦ ⟨.inl (hline p hp).1, fun hx ↦ (hline p hp).2 (hb p (hline p hp).1 hx)⟩⟩
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hls i hi
      exact ⟨ScratchAt.of_sameOutside h1 hk (R := fun q ↦ d'.get? q ≠ d.get? q) (fun _ hq ↦ Classical.not_not.mp hq)
        fun _ hj _ e ↦ e (hth _ (.inl (inRange_add hj))), h2, h3, h4, h5, fun p hp ↦ ⟨hk p (h6 p hp).1, (h6 p hp).2⟩,
          h7⟩
  · -- the pool between two dispatches
    right
    have hin := fun p hp ↦ (hin' p hp).1
    have harr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q := fun h2 q hq ↦
      hMs q (hin q (.inl ⟨h2, .inr (.inl hq)⟩))
    refine ⟨T, pool, wp, sc, htb, hoff, ProverAsm.Runtime.PoolReady.of_agree hp ⟨rfl, rfl⟩ hla (fun p _ h ↦ hk p h)
      (fun q hq _ ↦ ?_) (fun _ hb ↦ hb) (fun _ hb ↦ hb) (fun _ ho ↦ .inl ho)
      (fun q ⟨i, _, hi, hx⟩ ↦ hMs q (hin q (.inr (.inr (.inl ⟨i, hi, .inl hx⟩))))),
      fun h2 ↦ (hpl' h2).of_mem ⟨rfl, rfl⟩ fun p ↦ (ProverX64V3Clmul.Runtime.poolMem_congr_of harr p).mp, fun p hx ↦ ?_⟩
    · rcases hq with (h' | h' | h' | h' | h') | ⟨i, hi, h'⟩
      · exact hMs q (hin q (.inl h'))
      · exact htop q (Nat.lt_of_lt_of_le h' (by decide))
      · exact hpl q (Nat.lt_of_lt_of_le h' (by decide))
      · exact hth q (.inr (.inl h'))
      · exact hpn q h'
      · exact hMs q (hin q (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h'⟩)))
    · obtain ⟨h1, h2⟩ := hin' p (hx.imp_left fun h ↦ (ProverX64V3Clmul.Runtime.poolMem_congr_of harr p).mp h)
      exact ⟨.inl h1, hstill p h1 h2⟩

/-! ## The call -/

/-- **The ready state after `start`'s call** (`StartStep`), its memory with `TABLES`' buffers. `ht`, `hrand`, `hbuf`:
what
the call leaves of `TABLES` and of the random statics (`StartLeaves`): the buffers are the old ones, or blocks that the
call handed out. `hkeys`: the state's memory has no byte of `KEYS`. -/
theorem ReadyCall.start (himg : CallImage proveImageAll σ tb off n unit R buf cap m)
    (hr : ReadyCall σ tb cell off M t m.dmem) (hs : MemSafe proveImageAll σ M)
    (hm : ∀ p, M p → (m.dmem.get? p).isSome) (hcw : cell = tb + addrOf workerIdDtpoffLabel)
    (hkeys : ∀ p, M p → ¬ InRange (keysCell tb) 24 p) (hla : LiveApart σ m.dmem) (S : StartStep tb σ σ' m.dmem d')
    (ht : GPowTablesAt σ' d') (hrand : RandomStatics d') (hgot : GotSlots σ' d')
    (hbuf : gPowBlocks d' = gPowBlocks m.dmem ∨ ∀ b ∈ gPowBlocks d', b ∉ σ.live)
    (hbl : ∀ b ∈ gPowBlocks d', b ∈ σ'.live) :
    ReadyCall σ' tb cell off (withTables M d') t d' ∧ MemSafe proveImageAll σ' (withTables M d') ∧
      ∀ p, withTables M d' p → (d'.get? p).isSome := by
  have hSt : ∀ {q}, StatByte tb q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun hq ↦
    have h := (writable_facts himg (stat_image hq)).1
    ⟨h.1, h.2.1⟩
  have hSM : ∀ {q}, InRegions (startWrites tb) q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun hq ↦ hSt (written_stat hq)
  -- the state's memory is off what the call writes
  have hMo : ∀ p, M p → ¬ InRegions (startWrites tb) p := fun p hp hw ↦ by
    obtain ⟨a, ha, hx⟩ := written_obj hw
    have hsf := (hs p hp).2.2
    have hst : ∀ l : Label × Nat, (Obj.static l).In proveImageAll → ¬ InRange (addrOf l.1) l.2 p := fun l hl hq ↦
      hsf ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩), hq⟩
    cases a with
    | static l => exact hst l (written_in _ ha) hx
    | cell l =>
      simp only [writtenObjs, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Obj.cell.injEq] at ha
      subst ha
      exact hkeys p hp hx
  have hMk : ∀ p, M p → (m.dmem.get? p).isSome ∧ ¬ σ.own p := fun p hp ↦ ⟨hm p hp, (hs p hp).1⟩
  -- a new block has no byte that was the program's
  have hnew : ∀ {b q}, b ∈ σ'.live → InRange b.1 b.2 q → (m.dmem.get? q).isSome → ¬ σ.own q → b ∈ σ.live :=
    fun hb hx h1 h2 ↦ (S.new _ hb).resolve_right fun hn ↦ (hn _ hx).elim h2 fun h ↦ by
      rw [Option.isNone_iff_eq_none.mp h] at h1
      cases h1
  -- first the runtime's step, with the old bytes of `startWrites`
  obtain ⟨dm, h1, -, h3⟩ := exists_mem (InRegions (startWrites tb)) (fun _ ↦ False) m.dmem d'
  have h3 := fun q hq ↦ h3 q hq id
  have hold : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → dm.get? q = m.dmem.get? q := fun q ha hb ↦
    (Classical.em (InRegions (startWrites tb) q)).elim (h1 q) fun hn ↦ (h3 q hn).trans (S.same q ha hb hn)
  have hkd : Kept dm d' := fun q hq ↦ by
    by_cases hw : InRegions (startWrites tb) q
    · exact (S.keep q (hSM hw).1 (hSM hw).2).1
    · rwa [h3 q hw] at hq
  have hkm : ∀ q, (d'.get? q).isSome → (dm.get? q).isSome := fun q hq ↦ by
    by_cases hw : InRegions (startWrites tb) q
    · rw [h1 q hw]
      exact (hSM hw).1
    · rwa [h3 q hw]
  have hlm : LiveApart σ' dm := ⟨S.apart.1, S.apart.2.1, fun b hb ↦
    have h := S.apart.2.2 b hb
    ⟨fun i hi ↦ hkm _ (h.1 i hi), h.2⟩⟩
  have hHk : ∀ p, M p ∨ StatByte tb p → (m.dmem.get? p).isSome ∧ ¬ σ.own p := fun p hp ↦ hp.elim (hMk p) hSt
  have hq : Quiet σ σ' m.dmem dm (fun p ↦ M p ∨ StatByte tb p) := {
    threads := S.threads
    live := hlm
    same := fun p hp ↦ hold p (hHk p hp).1 (hHk p hp).2
    own := fun p hp ↦ (S.keep p (hHk p hp).1 (hHk p hp).2).2
    keep := fun b hb _ ↦ S.live b hb
    new := fun b hb ↦ (Classical.em (Meets (fun p ↦ M p ∨ StatByte tb p) b)).imp (fun ⟨p, hp, hx⟩ ↦
      hnew hb hx (hHk p hp).1 (hHk p hp).2) id }
  have hr1 : ReadyState σ' tb cell off M dm := hr.toReadyState.step hq (fun _ ↦ Iff.rfl) hcw
  have hgs : gPowBlocks dm = gPowBlocks m.dmem := gPowBlocks_same fun i hi ↦ h1 _
    ⟨_, List.mem_cons_self, inRange_add hi⟩
  have hoffb : ∀ p, (m.dmem.get? p).isSome → ¬ σ.own p → InRegions (gPowBlocks d') p → InRegions
    (gPowBlocks m.dmem) p :=
    fun p ha hb hx ↦ by
      rcases hbuf with e | hn
      · rwa [e] at hx
      · obtain ⟨b, hb', hx⟩ := hx
        exact absurd (hnew (hbl b hb') hx ha hb) (hn b hb')
  have hr2 := hr1.rewrite hcw himg himg.loader.scratch hkd S.apart (fun q hq ↦ (h3 q hq).symm) hMo ht hrand
    fun p hp hx ↦ by
      rw [hgs]
      exact hoffb p (hMk p hp).1 (hMk p hp).2 hx
  -- `TABLE`
  have hTk : ∀ p, TableMem t p → (m.dmem.get? p).isSome ∧ ¬ σ.own p := fun p hp ↦ by
    rcases table_facts (tb := tb) hr.table hp with hp | ⟨b, hb, hp⟩
    · exact ⟨(writable_facts himg hp).1.1, (writable_facts himg hp).1.2.1⟩
    · obtain ⟨i, hi, rfl⟩ := range_offset hp
      exact ⟨(hla.2.2 b hb).1 i hi, hla.1 b hb i hi⟩
  have hTt : DlogTableAt σ' d' t := by
    have h := DlogTableAt.of_agree hr.table fun p hp ↦ S.same p (hTk p hp).1 (hTk p hp).2 fun hw ↦
      stat_table himg hr.table (written_stat hw) hp
    obtain ⟨g1, g2, -, g4, g5⟩ := h
    refine ⟨g1, g2, fun p ⟨r, hr', hp⟩ ↦ ?_, g4, ?_⟩
    · obtain rfl := List.mem_singleton.mp hr'
      exact (S.keep p (hTk p (.inl hp)).1 (hTk p (.inl hp)).2).2
    · cases t with
      | none => exact g5
      | some g =>
        obtain ⟨hw0, hg, hgi, hbt, hdj⟩ := g5
        exact ⟨hw0, hg, hgi, fun b hb ↦ ⟨S.live b (hbt b hb).1, (hbt b hb).2⟩, hdj⟩
  have hBs : ∀ p, InRegions (gPowBlocks d') p → (d'.get? p).isSome ∧ ¬ σ'.own p ∧ GotApart p 1 := fun p ⟨b, hb, hx⟩ ↦ by
    have hl := hbl b hb
    obtain ⟨i, hi, rfl⟩ := range_offset hx
    exact ⟨(S.apart.2.2 b hl).1 i hi, S.apart.1 b hl i hi, (hgot.2.1 b hl).at_byte (inRange_add hi)⟩
  have hBi : ∀ p, InRegions (proveImageAll.fixed ++ proveImageAll.writable) p → ¬ InRegions (gPowBlocks d') p := by
    rintro p ⟨r, hr', hx⟩ hy
    obtain ⟨ha, hb⟩ := himg.held.held r hr'
    have hb := hb p hx
    have hp := BarFix.mapped ha hx
    obtain ⟨b, hb', hy⟩ := hy
    exact hb.2.1 b (hnew (hbl b hb') hy hp hb.1) hy
  refine ⟨{ hr2 with table := hTt, tableApart := fun p hp hx ↦ ?_ }, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rcases hp with hp | hp
    · exact hr.tableApart p hp hx
    · exact hr.tableApart p (hr.tablesMem p (hoffb p (hTk p hx).1 (hTk p hx).2 hp)) hx
  · rcases hp with hp | hp
    · exact ⟨(S.keep p (hMk p hp).1 (hMk p hp).2).2, (hs p hp).2⟩
    · exact ⟨(hBs p hp).2.1, (hBs p hp).2.2, fun hx ↦ hBi p hx hp⟩
  · rcases hp with hp | hp
    · exact (S.keep p (hMk p hp).1 (hMk p hp).2).1
    · exact (hBs p hp).1

end

end

#guard_axioms ReadyState.rewrite
#guard_axioms ReadyCall.start

end ProverAsm.Contract.Prove.EntryImage
