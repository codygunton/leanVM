module

public import ProverAsm.Witness.CommitMerkle
public import ProverAsm.Contract.Commit.TransformOnce
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.BarFix

/-!
# `transform`'s preconditions off the hole hold with the Merkle sink

`transform_preOnce_merkle`: `TransformPreOnce InHole` at the window of `transform_pre_merkle`. So its clauses hold
together: `transform`'s stack is off the hole and off the job's `Fresh`, the job's bytes are off what the pool's code
uses (there is one thread, the job's heap is empty at the entry, and `Fresh` is not data memory), the clauses of
`TransformPre` hold at the sink's stack `2 ^ 64`, and `CallerMem` holds (`callerMem_merkle`).

Two hypotheses stay. `hmodel` is the trusted steps at the stack `2 ^ 64`, where they are facts of the model
(`sinkStepsRealized_model`). `hsink` is the sink's code (`SinkAdmissibleOnce`). For the job of `commit_keeping`,
`pubRealized` and `runWinAdmissible` prove these. The model's flags are at `aM` here, below the hole.
-/

@[expose] public section

namespace ProverAsm.Witness.CommitMerkle

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash XmssAsm.Witness
  ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit
  ProverAsm.Contract.Commit.Merkle ProverAsm.Witness.Commit

attribute [local instance] ProverAsm.Witness.Commit.labels

/-- The witness's stack is below the hole. -/
theorem sTr_off_hole : ∀ q, scratchRet sTr 0 q → ¬ InHole q := fun q hq hh ↦ by
  have hs : (rspOf sTr - BitVec.ofNat 64 0).toNat + (0 + 8) ≤ 2 ^ 62 := by decide +kernel
  have := ((inRange_iff (by omega)).mp hq).2
  unfold InHole at hh
  omega

/-- The `call` slot of the sink's vtable, and `IN_TASK`'s byte. -/
abbrev vtR : BitVec 64 × Nat := (aTr.sink.vtable + BitVec.ofNat 64 vtableCall, 8)
abbrev itR : BitVec 64 × Nat := (scr.tbs 0 + addrOf inTaskDtpoffLabel, 1)

/-- What a dispatch reads and a worker uses with one thread: `TOPOLOGY`, `POOL`, the dispatcher's `WORKER_ID` (twice),
and the panic count. -/
def useLay : List (BitVec 64 × Nat) :=
  [(addrOf topologyLabel, topoBytes), (addrOf poolLabel, poolStaticBytes), (0x6000, 8),
    (addrOf globalPanicCountLabel, 8), (scr.tbs 0 + addrOf workerIdDtpoffLabel, 8)]

/-- The job's heap is empty at the entry. -/
theorem no_heap (q : BitVec 64) : ¬ HeapAt HM sTr.dmem q := fun ⟨b, hb, _⟩ ↦ by
  have hHM : HM sTr.dmem = [] := by
    show HM dm = []
    unfold HM merkleHeap
    split
    · exact absurd ‹_› not_once
    · rfl
  rw [hHM] at hb
  cases hb

/-- A `usize` is data memory. -/
theorem mapped_usize {a : BitVec 64} {n : Nat} (h : UsizeAt dm a n) : Mapped dm a 8 := fun i hi ↦ by
  rw [h.2 i hi]
  rfl

/-- `IN_TASK`'s byte is `0`. -/
theorem inTask_zero : sTr.dmem.get? itR.1 = some 0 := by
  show dm.get? (scr.tbs 0 + addrOf inTaskDtpoffLabel) = some 0
  have h := inTask_m.byte (i := 0) (by decide)
  rw [show ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a from BitVec.add_zero] at h
  exact h

/-- **Data memory off the builder** is not of the job, and not of its `Fresh`. -/
theorem off_job {r : BitVec 64 × Nat} (h : RegionsApart ownLay [r]) {q : BitVec 64} (hm : (dm.get? q).isSome)
    (hq : InRange r.1 r.2 q) : ¬ JobByte JM HM sTr.dmem q ∧ ¬ jM.Fresh q :=
  ⟨fun hx ↦ hx.elim (fun hx ↦ apart h (jM_in hx) (inRegions_head hq)) (no_heap q), fun hf ↦ arena_none hf hm⟩

/-- **What `transform` may write here**: the return address, the source's record, the window, the GOT slots, what a
dispatch uses, and the scratch. -/
def busyLay : List (BitVec 64 × Nat) :=
  [(rspOf sTr - BitVec.ofNat 64 0, 0 + 8), (0x32000, 32), (0x31000, 16), (0, 104)] ++ (useLay ++ scr.regions 1)

/-- A byte of data memory off `busyLay` is a `CallerByte`. -/
theorem callerByte_lay {r : BitVec 64 × Nat} (hm : Mapped dm r.1 r.2) (hb : RegionsApart [r] busyLay)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) : CallerByte 0 σ 1 0x4000 0x5000 0x6000 scr aTr sTr q := by
  have no : ∀ {x : BitVec 64 × Nat}, x ∈ busyLay → ¬ InRange x.1 x.2 q := fun hx hin ↦
    hb q (inRegions_head hq) ⟨_, hx, hin⟩
  have use : ∀ {x : BitVec 64 × Nat}, x ∈ useLay → ¬ InRange x.1 x.2 q := fun hx ↦
    no (List.mem_append_right _ (List.mem_append_left _ hx))
  refine ⟨mapped_inRange hm hq, id, fun l hl i hi hx ↦ ?_, no List.mem_cons_self,
    fun ⟨x, hx, hin⟩ ↦ no (List.mem_append_right _ (List.mem_append_right _ hx)) hin,
    no (x := (0x32000, 32)) (List.mem_cons_of_mem _ List.mem_cons_self),
    no (x := (0x31000, 16)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), ?_⟩
  · refine no (x := (0, 104)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))) ?_
    have hg : (gotAddr l).toNat + 8 ≤ 104 :=
      (show ∀ l ∈ runtimeSyms, (gotAddr l).toNat + 8 ≤ 104 by decide +kernel) l hl
    have e : (gotAddr l + BitVec.ofNat 64 i).toNat = (gotAddr l).toNat + i := toNat_add_ofNat (by omega)
    rw [← ProverAsm.Runtime.BarFix.one hx]
    refine (inRange_iff (a := 0) (n := 104) (by decide)).mpr ⟨Nat.zero_le _, ?_⟩
    rw [e]
    show _ < 0 + 104
    omega
  · rintro ((⟨h, -⟩ | hx | hx | hx | hx) | ⟨i, hi, ⟨h, -⟩ | hx⟩ | ⟨h, -⟩)
    · exact absurd h (by decide)
    · exact use List.mem_cons_self hx
    · exact use (List.mem_cons_of_mem _ List.mem_cons_self) hx
    · exact use (x := (0x6000, 8)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hx
    · exact use (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hx
    · exact absurd h (by decide)
    · obtain rfl : i = 0 := by omega
      exact use (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)))) hx
    · exact absurd h (by decide)

/-- The jump table of the gathered pass's closure at `0x6A000`: its words are `0`, its targets at its address. -/
theorem passTable_m : PassTableAt dm := by
  have e : addrOf passTable = (0x6A000 : BitVec 64) := by decide
  refine ⟨noWrap_of (by rw [e]; decide), fun i hi ↦ ⟨0, ?_, ?_⟩⟩
  · rw [e]
    exact jumpTable_m i hi
  · exact (show ∀ l ∈ passArms, (BitVec.ofNat 32 0).signExtend 64 + addrOf passTable = addrOf l by decide +kernel) _
      (List.getElem_mem hi)

/-- That table's bytes are data memory. -/
theorem mapped_table {d : DataMem} (h : PassTableAt d) : Mapped d (addrOf passTable) 16 := fun i hi ↦ by
  obtain ⟨v, hv, -⟩ := h.2 (i / 4) (show i / 4 < 4 by omega)
  have hb := hv.1 (i % 4) (Nat.mod_lt _ (by decide))
  rwa [ProverAsm.Runtime.add_ofNat_add, show 4 * (i / 4) + i % 4 = i by omega] at hb

/-- The table's header determines its buffers. -/
theorem ntt_buffers {ev tb : BitVec 64} (h : NttAt dm nttP ev tb 1) : ev = nttEv ∧ tb = nttTb := by
  have word : ∀ {a x y : BitVec 64}, UsizeAt dm a x.toNat → UsizeAt dm a y.toNat → x = y := fun hx hy ↦ by
    have e := (ProverAsm.Bus.X64.word_of_usizeAt hx).symm.trans (ProverAsm.Bus.X64.word_of_usizeAt hy)
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using e
  obtain ⟨⟨⟨_, -, h1, -⟩, -⟩, ⟨_, -, h2, -⟩, -⟩ := h
  obtain ⟨⟨⟨_, -, h1', -⟩, -⟩, ⟨_, -, h2', -⟩, -⟩ := nttAt_dm
  exact ⟨word h1 h1', word h2 h2'⟩

/-- **What the claims read is not of the job**: the table, `transform`'s tables and `SCRATCH`'s `tls_index` are data
memory off the builder. -/
theorem inputs_off (ht : TablesAt sTr 0 transformTables) {q : BitVec 64}
    (hq : InRegions (nttRegions nttP nttEv nttTb 1 ++ ProverAsm.Statement.tableRegions transformTables ++
      [(addrOf scratchTlsIndexLabel, 16)]) q) :
    ¬ JobByte JM HM sTr.dmem q ∧ ¬ jM.Fresh q := by
  have hdr : Mapped dm nttP 48 := fun i hi ↦ by
    have h : ∀ k < 6, Mapped dm (nttP + BitVec.ofNat 64 (8 * k)) 8 := fun k hk ↦ by
      interval_cases k
      · exact mapped_of (hold 8 (by decide +kernel)) 8 (by decide +kernel)
      · exact mapped_of (hold 9 (by decide +kernel)) 8 (by decide +kernel)
      · exact mapped_of (hold 10 (by decide +kernel)) 8 (by decide +kernel)
      · exact mapped_of (hold 11 (by decide +kernel)) 8 (by decide +kernel)
      · exact mapped_of (hold 12 (by decide +kernel)) 8 (by decide +kernel)
      · exact mapped_of (hold 13 (by decide +kernel)) 8 (by decide +kernel)
    have := h (i / 8) (by omega) (i % 8) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at this
  rw [nttRegions_eq] at hq
  have hap := regionsApart_of ownLay ([(nttP, 48), (nttEv, 8), (nttTb, 6144)] ++
    ProverAsm.Statement.tableRegions transformTables ++ [(addrOf scratchTlsIndexLabel, 16)]) (by decide +kernel)
  obtain ⟨r, hr, hin⟩ := hq
  have hm : Mapped dm r.1 r.2 := by
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hdr
        · exact mapped_of (hold 14 (by decide +kernel)) 8 (by decide +kernel)
        · exact mapped_of (hold 15 (by decide +kernel)) 6144 (by decide +kernel)
      · obtain ⟨t, h, rfl⟩ := List.mem_map.mp hr
        intro i hi
        show (sTr.dmem.get? _).isSome
        rw [(ht t h).1.1 i hi]
        rfl
    · obtain rfl := List.mem_singleton.mp hr
      exact scratchTls_m.1
  exact off_job (r := r) (fun p h1 ⟨x, hx, h2⟩ ↦ hap p h1 ⟨r, hr, List.mem_singleton.mp hx ▸ h2⟩)
    (mapped_inRange hm hin) hin

/-- **`transform`'s clause on its caller's memory holds here** (`CallerMem`). -/
theorem callerMem_merkle (hvt : VtablesAt dm transformVtables) :
    CallerMem 0 σ 1 0x4000 0x5000 0x6000 scr aTr (scr.tbs 0 + addrOf inTaskDtpoffLabel) sTr := by
  have hit : Mapped dm itR.1 1 := fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [show itR.1 + BitVec.ofNat 64 0 = itR.1 from BitVec.add_zero _]
    show (sTr.dmem.get? itR.1).isSome
    rw [inTask_zero]
    rfl
  have byte : ∀ {r : BitVec 64 × Nat}, Mapped dm r.1 r.2 → RegionsApart [r] (itR :: busyLay) → ∀ q, InRange r.1 r.2 q →
      CallerByte 0 σ 1 0x4000 0x5000 0x6000 scr aTr sTr q ∧ q ≠ scr.tbs 0 + addrOf inTaskDtpoffLabel :=
    fun hm hb q hq ↦ ⟨callerByte_lay hm (fun q h1 h2 ↦ hb q h1 (inRegions_cons_of h2)) hq, fun e ↦
      hb q (inRegions_head hq) (inRegions_head (e ▸ ProverAsm.Runtime.BarFix.self _))⟩
  have harg : Mapped dm (off (rspOf sTr) 8) 8 := mapped_at (hold 24 (by decide +kernel)) 8 8 (by decide +kernel)
  have hrec : Mapped dm aTr.win windowBytes := fun i hi ↦ by
    have hi : i < 40 := hi
    have h : ∀ k < 5, Mapped dm (0x30000 + BitVec.ofNat 64 (8 * k)) 8 := fun k hk ↦ by
      interval_cases k
      · exact mapped_of (hold 26 (by decide +kernel)) 8 (by decide +kernel)
      · exact mapped_of (hold 27 (by decide +kernel)) 8 (by decide +kernel)
      · exact mapped_of (hold 28 (by decide +kernel)) 8 (by decide +kernel)
      · exact mapped_of (hold 29 (by decide +kernel)) 8 (by decide +kernel)
      · exact mapped_of (hold 30 (by decide +kernel)) 8 (by decide +kernel)
    have := h (i / 8) (by omega) (i % 8) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at this
  exact {
    arg := fun q hq ↦ callerByte_lay (r := (off (rspOf sTr) 8, 8)) harg
      (regionsApart_of _ _ (by decide +kernel)) hq
    argSource := .inr (by decide +kernel)
    argResult := .inr (by decide +kernel)
    inTask := callerByte_lay (r := itR) hit (regionsApart_of _ _ (by decide +kernel)) (ProverAsm.Runtime.BarFix.self _)
    itArg := fun hx ↦ regionsApart_of [itR] [(off (rspOf sTr) 8, 8)] (by decide +kernel) _
      (inRegions_head (ProverAsm.Runtime.BarFix.self _)) (inRegions_head hx)
    itArgs := fun ev tb hN hx ↦ by
      obtain ⟨rfl, rfl⟩ := ntt_buffers hN
      rw [aTr_regions] at hx
      exact regionsApart_of [itR] _ (by decide +kernel) _ (inRegions_head (ProverAsm.Runtime.BarFix.self _)) hx
    itRo := fun h ↦ absurd h (by decide)
    ro := callerRo_cases (byte tlsIndex_m.1 (regionsApart_of _ _ (by decide +kernel)))
      (byte scratchTls_m.1 (regionsApart_of _ _ (by decide +kernel)))
      (byte (mapped_table passTable_m) (regionsApart_of _ _ (by decide +kernel)))
      fun v hv ↦ byte (hvt v hv).1.1 fun q h1 h2 ↦
        regionsApart_of (transformVtables.map fun v ↦ (addrOf v.1 + BitVec.ofNat 64 vtableCall, 8)) (itR :: busyLay)
          (by decide +kernel) q (h1.elim fun r ⟨hr, hin⟩ ↦
            ⟨_, List.mem_map_of_mem hv, List.mem_singleton.mp hr ▸ hin⟩) h2
    inTaskIndex := ⟨tlsIndex_m.1, noWrap_of (by decide), tlsIndex_m.2⟩
    scratchIndex := scratchTls_m
    table := passTable_m
    record := hrec
    lanes := by decide
    msgNe := by decide
    winNe := by decide
    dtpoff := scratchDtpoff_scr
    cxa := cxaLinked }

/-- **The Merkle sink's job meets `transform`'s preconditions off the hole**, in a program `exe` whose sink code
realizes the claims' steps for the calls whose stacks are off the hole (`hsink`). -/
theorem transform_preOnce_merkle [H : Host] (hl : @instLabelsOfHost H = labels) (exe : Executable) (Ss : Nat) (L : DataMem → List (BitVec 64 × Nat))
    (O : List (BitVec 64 × Nat)) (hLa : ∀ d, AlignedWords (L d)) (hOa : AlignedWords O)
    (hmodel : SinkStepsRealized exe rt (2 ^ 64) aTr.sink jM JM HM 1 2 aTr.firstRow (aTr.blockLog 1) blkM L O
      (Ctx.mStepsL (cstep cxW pM wBase wUptr 2 0 ArenaM (fun _ ↦ aM)) 0) l0
      (jM.Ready aTr.firstRow aTr.windowRows (aTr.blockLog 1) blkM) (MerkleSame pM ArenaM FreeM))
    (hsink : SinkAdmissibleOnce InHole (dispatchRo 1) exe rt Ss 1 aTr jM JM HM) :
    TransformPreOnce InHole exe rt 0 Ss σ 1 0x4000 0x5000 0x6000 scr aTr jM JM HM sTr := by
  have hpre0 := transform_pre_merkle hl exe (2 ^ 64) L O hLa hOa hmodel
  have hpre := hpre0
  unfold TransformPre at hpre
  have hpool : ∀ q, @DispatchReads (@instLabelsOfHost H) 0x4000 0x5000 1 0x6000 sTr.dmem q → (sTr.dmem.get? q).isSome := fun q hq ↦ PoolReady.reads_mapped hpre.2.2.2.1 (.inl hq)
  rw [hl] at hpre hpool
  have hsink' := hsink
  unfold SinkAdmissibleOnce dispatchRo at hsink'
  unfold TransformPreOnce TransformPreOnceTo dispatchRo
  rw [hl] at hsink' ⊢
  have hs : StackOk sTr 0 := hpre.2.2.1.1
  have hvt : VtablesAt dm transformVtables := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hvt, -⟩ := id hpre
    exact hvt
  have htab : TablesAt sTr 0 transformTables := by
    obtain ⟨-, -, -, -, -, -, -, -, htab, -⟩ := id hpre
    exact htab
  obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, -, s0, s1, s2, s3, -, -, -, -, -, -, -, -,
    ⟨⟨hvm, -⟩, -⟩, hres, -⟩ := id hpre
  have vt_mapped : ∀ {q}, InRange vtR.1 vtR.2 q → (dm.get? q).isSome := fun hq ↦ mapped_inRange hvm hq
  have hres : Mapped dm 0x36000 48 := hres
  have hsrc : Mapped dm 0x32000 32 := fun i hi ↦ by
    have h : ∀ k < 4, Mapped dm (0x32000 + BitVec.ofNat 64 (8 * k)) 8 := fun k hk ↦ by
      interval_cases k
      · exact mapped_usize s0
      · exact mapped_usize s1
      · exact mapped_usize s2
      · exact mapped_usize s3
    have := h (i / 8) (by omega) (i % 8) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at this
  refine ⟨fun q hq ↦ ⟨sTr_off_hole q hq, fun hf ↦ ?_⟩, fun _ _ h ↦ absurd h.1 (by decide),
    fun q hq ↦ absurd hq (no_heap q),
    fun q ha ↦ ⟨fun hc ↦ arena_none ha (hpool q hc), ?_,
      fun h ↦ absurd h.1 (by decide)⟩, fun d d' hs q hj hf hc ↦ ?_, ⟨fun q hq hs ↦ ?_, fun h ↦ absurd h (by decide)⟩,
    ⟨fun i hi q hq hf ↦ arena_none hf (mapped_free ⟨i, hi, hq⟩), fun q hq ↦ ?_, fun q hq ↦ ?_, fun v hv q hq hx ↦ ?_,
      fun q hq ↦ ?_, fun q hq ↦ ?_, fun ev tb hN q hq ↦ ?_, fun l hl q hq hf ↦ ?_⟩,
    ⟨fun q hq hx ↦ ?_, fun q hq e ↦ ?_, ⟨?_, ?_⟩, ?_⟩, ⟨2 ^ 64, hpre0⟩, hsink',
    callerMem_merkle hvt⟩
  · have hm := hs.2.2 _ (show (q - (rspOf sTr - BitVec.ofNat 64 0)).toNat < 0 + 8 from hq)
    rw [← ProverAsm.Runtime.eq_add_of_inRange (show InRange (rspOf sTr - BitVec.ofNat 64 0) (0 + 8) q from hq)] at hm
    exact arena_none hf hm
  · rintro (⟨h, -⟩ | ⟨v, hv, hin⟩)
    · exact absurd h (by decide)
    · exact arena_none ha (mapped_inRange (hvt v hv).1.1 hin)
  · exact (show MerkleSame pM ArenaM FreeM d d' from hs).outside q hf hc fun hp ↦ hj (.inl (.inl hp))
  · exact regionsApart_of (scr.regions 1) [(rspOf sTr - BitVec.ofNat 64 0, 0 + 8)] (by decide +kernel) q hq
      ⟨_, List.mem_cons_self, hs⟩
  · -- the `call` slot of the sink's vtable
    have hS : InRegions [vtR] q := inRegions_head hq
    refine ⟨fun hx ↦ ?_, id, fun l hl' i hi hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_, no_heap q,
      fun hf ↦ arena_none hf (vt_mapped hq)⟩
    · exact apart (regionsApart_of [vtR] [(rspOf sTr - BitVec.ofNat 64 0, 0 + 8)] (by decide +kernel)) hS
        (inRegions_head hx)
    · obtain ⟨h1, h2⟩ := (inRange_iff (show vtR.1.toNat + vtR.2 ≤ 2 ^ 64 by decide +kernel)).mp hq
      have hg : (gotAddr l).toNat + 8 ≤ 104 :=
        (show ∀ l ∈ runtimeSyms, (gotAddr l).toNat + 8 ≤ 104 by decide +kernel) l hl'
      rw [hl] at hx
      have hv : 104 ≤ vtR.1.toNat := by decide +kernel
      have e : (gotAddr l + BitVec.ofNat 64 i).toNat = (gotAddr l).toNat + i := toNat_add_ofNat (by omega)
      rw [← ProverAsm.Runtime.BarFix.one hx, e] at h1
      omega
    · exact apart (regionsApart_of [vtR] (scr.regions 1) (by decide +kernel)) hS hx
    · rw [hl] at hx
      refine apart (regionsApart_of [vtR] useLay (by decide +kernel)) hS ?_
      rcases hx with (⟨h, -⟩ | hx | hx | hx | hx) | ⟨i, hi, ⟨h, -⟩ | hx⟩ | ⟨h, -⟩
      · exact absurd h (by decide)
      · exact ⟨_, List.mem_cons_self, hx⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hx⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hx⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), hx⟩
      · exact absurd h (by decide)
      · obtain rfl : i = 0 := by omega
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self))), hx⟩
      · exact absurd h (by decide)
  · exact ⟨fun hx ↦ apart (regionsApart_of [vtR] [(0x31000, 16)] (by decide +kernel)) (inRegions_head hq)
        (inRegions_head hx),
      fun hx ↦ apart (regionsApart_of [vtR] [(0x32000, 32)] (by decide +kernel)) (inRegions_head hq)
        (inRegions_head hx)⟩
  · exact apart (regionsApart_of (transformVtables.map fun v ↦ (@addrOf labels v.1 + BitVec.ofNat 64 vtableCall, 8))
      [(0x31000, 16)] (by decide +kernel))
      ⟨(@addrOf labels v.1 + BitVec.ofNat 64 vtableCall, 8), List.mem_map.2 ⟨v, hv, rfl⟩, by rw [hl] at hq; exact hq⟩
      (inRegions_head (show InRange 0x31000 16 q from hx))
  · have hq : InRange 0x36000 48 q := hq
    exact off_job (r := (0x36000, 48)) (regionsApart_of ownLay _ (by decide +kernel)) (mapped_inRange hres hq) hq
  · have hq : InRange 0x32000 32 q := hq
    exact off_job (r := (0x32000, 32)) (regionsApart_of ownLay _ (by decide +kernel)) (mapped_inRange hsrc hq) hq
  · obtain ⟨rfl, rfl⟩ := ntt_buffers hN
    rw [hl] at hq
    exact inputs_off htab hq
  · rw [‹@instLabelsOfHost H = labels›] at hq
    exact arena_none hf (mapped_inRange (hpre.2.2.1.2.2.2.2.1.1 l hl).1.1 hq)
  · exact apart (regionsApart_of ownLay [vtR] (by decide +kernel)) (jM_in hx) (inRegions_head hq)
  · exact apart (regionsApart_of [vtR] [itR] (by decide +kernel)) (inRegions_head hq) (inRegions_head (by
      rw [e]
      exact ProverAsm.Runtime.BarFix.self _))
  · exact fun hx ↦ hx.elim (fun hx ↦ apart (regionsApart_of ownLay [itR] (by decide +kernel)) (jM_in hx)
      (inRegions_head (ProverAsm.Runtime.BarFix.self _))) (no_heap _)
  · exact fun hf ↦ arena_none hf (by
      show (sTr.dmem.get? itR.1).isSome
      rw [inTask_zero]
      rfl)
  · exact inTask_zero

end ProverAsm.Witness.CommitMerkle

#guard_axioms ProverAsm.Witness.CommitMerkle.transform_preOnce_merkle
