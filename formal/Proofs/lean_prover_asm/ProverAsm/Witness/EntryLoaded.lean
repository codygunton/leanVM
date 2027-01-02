module

public import ProverAsm.Contract.Prove.LoadedImage
public import ProverAsm.Runtime.LibcWitness.SetupRun
public import ProverAsm.Runtime.LibcWitness.Together
import all ProverAsm.Runtime.LibcWitness.Setup
import ProverAsm.Heavy

/-!
# One entry state for the runtime and a loaded image

`entry_witness`: on the witness host of `ProverAsm/Runtime/LibcWitness`, one memory `dm` and one entry state `mE` meet
all clauses of `EntryImagePre` together: the input, the output, the stack, the runtime's contracts and precondition,
and the loaded image `wImage`, all at the same runtime state, thread block and offset. So the clauses do not exclude
each other, and `entryPre_witness` gives a closed start of `EntryPre` itself.

**What it does not show.** `wImage` is not the image of an entry. It holds the objects that the pool's setup reads:
these have labels on this host, and their real bytes. Its one jump table is a stand-in: a table of one entry at a
constant's label, with itself as its target. It has no weak symbol. The witness host's program is a small library, not
the pinned prover, so nothing here says that the pinned functions are placed. The input is one instruction with no
hint; that it is a `ValidInput` is not stated.

The memory is the pool setup's (`SetupRun.mem`) with two changes: `TOPOLOGY`'s `Once` word is `3`, as at a first call,
and the input's words are at `0x28000000`.
-/

namespace ProverAsm.Witness.EntryLoaded

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.SetupRun
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (leBytes zeros Areas Encodes OpRec AllPairs WordsAt InputAt OutputAt EntryPre TableDataAt)

attribute [local instance] ProverAsm.Runtime.LibcWitness.host

@[expose] public section

/-! ## The memory -/

/-- The input's bytes from `0x28000000`: the address of its one instruction record, `0x28000200`; the record count and
the rate, both `1`; the rest `0`, the record's twelve words among it. -/
def argByte (k : Nat) : UInt8 :=
  if k < 8 then UInt8.ofNat (0x28000200 / 256 ^ k) else if k = 8 ∨ k = 184 then 1 else 0

/-- The memory's bytes. -/
def bytE (i : Nat) : UInt8 :=
  if 0x28000000 ≤ i ∧ i < 0x28000400 then argByte (i - 0x28000000) else if i = 0x8010 then 3 else byt i

/-- The entry's data memory: every byte below `0x40001000`. -/
def dm : DataMem := writeBytes ∅ 0#64 bytE 0x40001000

theorem dm_get (p : BitVec 64) : dm.get? p = if p.toNat < 0x40001000 then some (bytE p.toNat) else none := by
  rw [dm, get?_writeBytes _ _ _ _ _ (by decide), BitVec.sub_zero, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.getElem?_empty]

theorem dm_some {p : BitVec 64} (h : p.toNat < 0x40001000) : (dm.get? p).isSome := by
  rw [dm_get, ite_eq_left h]
  rfl

/-- The memory is the setup's but at `TOPOLOGY`'s `Once` word and in the input. -/
theorem dm_same {p : BitVec 64} (h : p.toNat ≠ 0x8010) (h' : p.toNat < 0x28000000 ∨ 0x28000400 ≤ p.toNat) :
    dm.get? p = mem.get? p := by
  have hb : bytE p.toNat = byt p.toNat := by rw [bytE, ite_eq_right (by omega), ite_eq_right h]
  rw [dm_get, mem_get, hb]

theorem dm_arg {p : BitVec 64} (h : 0x28000000 ≤ p.toNat) (h' : p.toNat < 0x28000400) :
    dm.get? p = some (argByte (p.toNat - 0x28000000)) := by
  rw [dm_get, ite_eq_left (by omega), bytE, ite_eq_left ⟨h, h'⟩]

theorem nat_ofNat {A : Nat} (h : A < 2 ^ 64) : (BitVec.ofNat 64 A).toNat = A := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem nat_add {A i : Nat} (h : A + i < 2 ^ 64) : (BitVec.ofNat 64 A + BitVec.ofNat 64 i).toNat = A + i := by
  rw [← BitVec.ofNat_add]
  exact nat_ofNat h

theorem dm_mapped {A n : Nat} (h : A + n ≤ 0x40001000) : Mapped dm (BitVec.ofNat 64 A) n := fun i hi =>
  dm_some (by rw [nat_add (by omega)]; omega)

/-- A range of addresses that the two changes leave alone. -/
def Still (A n : Nat) : Prop := (A + n ≤ 0x8010 ∨ 0x8010 < A) ∧ (A + n ≤ 0x28000000 ∨ 0x28000400 ≤ A) ∧ A + n < 2 ^ 64

theorem word_still {A n v : Nat} (h : ProverAsm.Runtime.WordAt mem (BitVec.ofNat 64 A) n v) (hs : Still A n) :
    ProverAsm.Runtime.WordAt dm (BitVec.ofNat 64 A) n v := h.of_agree fun i hi => by
  obtain ⟨h1, h2, h3⟩ := hs
  have e := nat_add (A := A) (i := i) (by omega)
  exact dm_same (by omega) (by omega)

theorem bytes_still {A : Nat} {bs : List UInt8} (h : BytesAt mem (BitVec.ofNat 64 A) bs) (hs : Still A bs.length) :
    BytesAt dm (BitVec.ofNat 64 A) bs := fun i hi => by
  obtain ⟨h1, h2, h3⟩ := hs
  have e := nat_add (A := A) (i := i) (by omega)
  exact (dm_same (by omega) (by omega)).trans (h i hi)

/-! ## The entry state -/

/-- The entry: RSP at `0x40000008`, the input at `0x28000000`, the output's struct at `0x28000300`. -/
def mE : MachineData where
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp
  regs := { rsp := 0x40000008, rdi := 0x28000000, rsi := 0x28000300 }
  dmem := dm

/-- The input's areas. -/
def argR (p : BitVec 64) : Prop := 0x28000000 ≤ p.toNat ∧ p.toNat < 0x28000260

/-- The stack the entry gets, `0x4000` bytes: the runtime's `64` and the frames'. -/
abbrev stackE : Nat := 0x4000

theorem stack_at {q : BitVec 64} (h : scratchRet mE stackE q) : 0x3FFFC008 ≤ q.toNat ∧ q.toNat < 0x40000010 :=
  rgN (A := 0x3FFFC008) (n := 0x4008) h (by decide)

theorem out_at {q : BitVec 64} (h : InRange (reg mE .rsi) 32 q) : 0x28000300 ≤ q.toNat ∧ q.toNat < 0x28000320 :=
  rgN (A := 0x28000300) (n := 32) h (by decide)

theorem no_buf {unit : Nat} {q : BitVec 64} : ¬ InRange 0#64 (unit * 0) q := by
  unfold InRange
  rw [Nat.mul_zero]
  exact Nat.not_lt_zero _

theorem not_own {q : BitVec 64} (h : q.toNat < 0x10000000 ∨ 0x20000000 ≤ q.toNat) : ¬ σ0.own q := fun ho => by
  have := heapInvS.own_heap ho
  omega

theorem rtPreE : RtPre (wrt 64) 64 σ0 mE := by
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := rtPreS
  refine ⟨⟨h1.1, h1.2.1, dm_mapped (A := 0x3FFFFFC8) (n := 72) (by decide)⟩,
    (wrt 64).inv_frame _ _ _ ⟨_, heapInvS⟩ fun p hp => ?_,
    ⟨(fun _ h => nomatch h), .nil, (fun _ h => nomatch h)⟩, h4, GotSlots.frame h5 fun l hl i hi => ?_, h6⟩
  · have := heapInvS.own_heap hp
    exact dm_same (by omega) (by omega)
  · have := gotAddr_bounds hl hi
    exact dm_same (by omega) (by omega)

/-! ## The image -/

/-- The tables: the workers' name template, `dlsym`'s name, the decimal digits and the UTF-8 lengths. -/
def wTables : List (Label × List UInt8) :=
  [(poolNameTemplateLabel, poolNameTemplate), (minStackNameLabel, minStackName),
    (".Lanon.0f363c1c2085502831f1e7e323c26323.194", topoDigits),
    (".Lanon.0f363c1c2085502831f1e7e323c26323.199", topoUtf8Widths)]

/-- The relocated words: the pool's closure, `String`'s `write_str`, a worker's start and its handle. -/
def wSlots : List (Label × Nat × Label) :=
  [(poolOnceVtableLabel, 32, poolOnceClosureLabel), (topoStrWriteTable, 24, topoWriteStr),
    (startVtableLabel, 24, startCallLabel), (handleVtableLabel, 32, handleClosureLabel)]

/-- The GOT slots besides the runtime's. -/
def wGot : List Label := threadSyms ++ poolLibcSyms

/-- The `tls_index`es. -/
def wTls : List Label := [spawnHooksTlsIndexLabel, currentTlsIndexLabel, workerIdTlsIndexLabel]

/-- The writable statics. -/
def wStatics : List (Label × Nat) :=
  [(topologyLabel, 24), (poolLabel, 16), (globalPanicCountLabel, 8), (spawnMinLabel, 8), (minStackDlsymLabel, 8),
    (envLockLabel, 12), (threadCounterLabel, 8), (dtorsKeyLabel, 16)]

/-- The dispatcher's thread-locals. -/
def wLocals : List (Label × Nat) :=
  [(scratchDtpoffLabel, 40), (workerIdDtpoffLabel, 8), (inTaskDtpoffLabel, 1), (spawnHooksDtpoffLabel, 16)]

/-- **The image of the witness**: what the pool's setup reads, and a stand-in for a jump table. -/
def wImage : Image where
  tables := wTables
  parts := [(minStackNameLabel, 22, [0])]
  reads := [(".LCPI593_0", 16)]
  aligns := [(".LCPI1071_0", 16), (hrkPathError, 4), (dtorsKeyLabel, 8)]
  slots := wSlots
  jumps := [(".LCPI1071_0", [".LCPI1071_0"])]
  got := wGot
  tls := wTls
  statics := wStatics
  onces := [(topologyLabel, 16), (poolLabel, 8)]
  locals := wLocals
  groups := [([(poolNameTemplateLabel, poolNameTemplate), (minStackNameLabel, minStackName)],
    [(startVtableLabel, 24)])]

theorem addr_off {l : Label} {A o : Nat} (h : addrOf l = BitVec.ofNat 64 A) :
    addrOf l + BitVec.ofNat 64 o = BitVec.ofNat 64 (A + o) := by rw [h, ← BitVec.ofNat_add]

theorem slot_mem : ∀ l ∈ wGot, l ∈ slotSyms := by decide +kernel

theorem got_at {l : Label} (hl : l ∈ wGot) :
    ∃ A, gotAddr l = BitVec.ofNat 64 A ∧ 0xA068 ≤ A ∧ A + 8 ≤ 0xA0E0 := by
  obtain ⟨j, hj, h1, h2⟩ := host_slots l (slot_mem l hl)
  have hc : ∀ j < 13, slotSyms.getD j "" ∉ wGot := by decide +kernel
  have h13 : 13 ≤ j := Classical.byContradiction fun h => hc j (by omega) (h1 ▸ hl)
  exact ⟨0xA000 + 8 * j, h2, by omega, by omega⟩

/-- The read-only objects are in `[0xB000, 0xB500)`, and off the three `tls_index`es. -/
theorem readOnly_at {r : BitVec 64 × Nat} (hr : r ∈ wImage.readOnly) :
    ∃ A, r.1 = BitVec.ofNat 64 A ∧ 0xB000 ≤ A ∧ A + r.2 ≤ 0xB500 ∧
      (A + r.2 ≤ 0xB040 ∨ (0xB050 ≤ A ∧ A + r.2 ≤ 0xB340) ∨ 0xB370 ≤ A) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -, -, -⟩ := host_imgs
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      change t ∈ wTables at ht
      simp only [wTables, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨0xB080, h4, by decide, by decide +kernel, by decide +kernel⟩
      · exact ⟨0xB0A0, h5, by decide, by decide +kernel, by decide +kernel⟩
      · exact ⟨0xB100, h6, by decide, by decide +kernel, by decide +kernel⟩
      · exact ⟨0xB200, h7, by decide, by decide +kernel, by decide +kernel⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨0xB0A0 + 22, addr_off h5, by decide, by decide, by decide⟩
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      change t ∈ wSlots at ht
      simp only [wSlots, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨0xB000 + 32, addr_off h1, by decide, by decide, by decide⟩
      · exact ⟨0xB300 + 24, addr_off h8, by decide, by decide, by decide⟩
      · exact ⟨0xB380 + 24, addr_off host_startVtable, by decide, by decide, by decide⟩
      · exact ⟨0xB3C0 + 32, addr_off host_handleVtable, by decide, by decide, by decide⟩
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
        obtain rfl := List.mem_singleton.mp ht
        exact ⟨0xB070, h3, by decide, by decide, by decide⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
        obtain rfl := List.mem_singleton.mp ht
        exact ⟨0xB060, h2, by decide, by decide, by decide⟩

/-- The three `tls_index`es. -/
theorem tls_at {l : Label} (hl : l ∈ wTls) :
    ∃ A, addrOf l = BitVec.ofNat 64 A ∧ (A = 0xB040 ∨ A = 0xB340 ∨ A = 0xB360) := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -, -, -⟩ := host_imgs
  simp only [wTls, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact ⟨0xB040, host_hooksIdx, .inl rfl⟩
  · exact ⟨0xB340, host_currentIdx, .inr (.inl rfl)⟩
  · exact ⟨0xB360, h9, .inr (.inr rfl)⟩

/-- What the program only reads is in `[0xA068, 0xB500)`. -/
theorem fixed_at {r : BitVec 64 × Nat} (hr : r ∈ wImage.fixed) :
    ∃ A, r.1 = BitVec.ofNat 64 A ∧ 0xA068 ≤ A ∧ A + r.2 ≤ 0xB500 := by
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨A, e, a1, a2, -⟩ := readOnly_at hr
    exact ⟨A, e, Nat.le_trans (by decide) a1, a2⟩
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      have hl : l ∈ wGot := (List.mem_append.mp hl).elim id fun h => absurd h List.not_mem_nil
      obtain ⟨A, e, a1, a2⟩ := got_at hl
      exact ⟨A, e, a1, Nat.le_trans a2 (by decide)⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      obtain ⟨A, e, ha⟩ := tls_at hl
      refine ⟨A, e, ?_, ?_⟩
      · omega
      · show A + 16 ≤ 0xB500
        omega

/-- The writable statics are in `[0x8000, 0x9900)`. -/
theorem writable_at {l : Label × Nat} (hl : l ∈ wStatics) :
    ∃ A, addrOf l.1 = BitVec.ofNat 64 A ∧ 0x8000 ≤ A ∧ A + l.2 ≤ 0x9900 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12⟩ := host_imgs
  simp only [wStatics, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0x8000, host_topo, by decide, by decide⟩
  · exact ⟨0x8800, host_pool, by decide, by decide⟩
  · exact ⟨0x9800, host_panic, by decide, by decide⟩
  · exact ⟨0x9300, host_spawnMin, by decide, by decide⟩
  · exact ⟨0x9308, host_dlsym, by decide, by decide⟩
  · exact ⟨0x9310, host_envLock, by decide, by decide⟩
  · exact ⟨0x9200, host_counter, by decide, by decide⟩
  · exact ⟨0x9208, h12, by decide, by decide⟩

/-- The thread's block. -/
abbrev tbE : BitVec 64 := BitVec.ofNat 64 tlsBase

/-- The thread-locals are in `[0x30000000, 0x30000100)`. -/
theorem cell_at {l : Label × Nat} (hl : l ∈ wLocals) :
    ∃ A, tbE + addrOf l.1 = BitVec.ofNat 64 A ∧ 0x30000000 ≤ A ∧ A + l.2 ≤ 0x30000100 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := host_imgs
  simp only [wLocals, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact ⟨0x30000000, by rw [h11]; decide, by decide, by decide⟩
  · exact ⟨0x30000080, by rw [host_wid]; decide, by decide, by decide⟩
  · exact ⟨0x30000090, by rw [host_inTask]; decide, by decide, by decide⟩
  · exact ⟨0x300000C8, by rw [host_spawnHooks]; decide, by decide, by decide⟩

/-- A region of the image, by address. -/
theorem all_at {r : BitVec 64 × Nat} (hr : r ∈ wImage.fixed ++ wImage.writable) :
    ∃ A, r.1 = BitVec.ofNat 64 A ∧ 0x8000 ≤ A ∧ A + r.2 ≤ 0xB500 ∧ (A + r.2 ≤ 0xA000 ∨ 0xA068 ≤ A) := by
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨A, e, h1, h2⟩ := fixed_at hr
    exact ⟨A, e, by omega, h2, .inr h1⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    obtain ⟨A, e, h1, h2⟩ := writable_at hl
    exact ⟨A, e, h1, Nat.le_trans h2 (by decide), .inl (Nat.le_trans h2 (by decide))⟩

/-! ## The five parts -/

theorem link_ok : LinkOk wImage where
  gotOff r hr l hl := by
    have hl : l ∈ wGot := (List.mem_append.mp hl).elim id fun h => absurd h List.not_mem_nil
    obtain ⟨A, e, h1, h2⟩ : ∃ A, r.1 = BitVec.ofNat 64 A ∧ 0xB000 ≤ A ∧ A + r.2 ≤ 0xB500 := by
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨A, e, a1, a2, -⟩ := readOnly_at hr
        exact ⟨A, e, a1, a2⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
        obtain ⟨A, e, ha⟩ := tls_at ha
        exact ⟨A, e, by omega, by show A + 16 ≤ 0xB500; omega⟩
    obtain ⟨B, e', h3, h4⟩ := got_at hl
    unfold Apart
    rw [e, e', nat_ofNat (by omega), nat_ofNat (by omega)]
    omega
  tlsOff l hl r hr := by
    obtain ⟨A, e, ha⟩ := tls_at hl
    obtain ⟨B, e', -, h2, h3⟩ := readOnly_at hr
    unfold Apart
    rw [e, e', nat_ofNat (by omega), nat_ofNat (by omega)]
    omega
  noWrap r hr := by
    obtain ⟨A, e, -, h2, -⟩ := all_at hr
    unfold NoWrap
    rw [e, nat_ofNat (by omega)]
    omega
  got r hr := by
    obtain ⟨A, e, -, h2, h3⟩ := all_at hr
    rw [e]
    refine gotApart_of fun q hq => ?_
    have := rgN hq (by omega)
    omega
  off r hr w hw q hq hq' := by
    obtain ⟨A, e, h1, h2⟩ := fixed_at hr
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
    obtain ⟨B, e', h3, h4⟩ := writable_at hl
    rw [e] at hq
    change InRange (addrOf l.1) l.2 q at hq'
    rw [e'] at hq'
    have := rgN hq (by omega)
    have := rgN hq' (by omega)
    omega
  align a ha := by
    obtain ⟨-, -, h3, -, -, -, -, -, -, h10, -, h12⟩ := host_imgs
    change a ∈ [(".LCPI1071_0", 16), (hrkPathError, 4), (dtorsKeyLabel, 8)] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · rw [h3]; decide
    · rw [h10]; decide
    · rw [h12]; decide
  apart a ha b hb hab := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12⟩ := host_imgs
    change a ∈ wStatics at ha
    change b ∈ wStatics at hb
    simp only [wStatics, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab
      | (dsimp only
         simp only [host_topo, host_pool, host_panic, host_spawnMin, host_dlsym, host_envLock, host_counter, h12]
         unfold Apart
         decide)
  groups g hg := by
    obtain ⟨-, -, -, h4, h5, -, -, -, -, -, -, -⟩ := host_imgs
    obtain rfl := List.mem_singleton.mp hg
    refine .of_pairwise ?_
    have e4 : (Kraken.label! poolNameTemplateLabel).toBitVec = 0xB080#64 := h4
    have e5 : (Kraken.label! minStackNameLabel).toBitVec = 0xB0A0#64 := h5
    have e6 := addr_off (o := 24) host_startVtable
    simp only [ProverAsm.Statement.tableRegions, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff,
      implies_true, List.Pairwise.nil, and_true]
    rw [e4, e5, e6]
    unfold Apart
    decide

theorem mem_tables {t : Label × List UInt8} (ht : t ∈ wTables) : TableDataAt mem t := by
  obtain ⟨-, -, -, h4, h5, h6, h7, -, -, -, -, -⟩ := host_imgs
  obtain ⟨-, i1, i2, i3, i4, -, -, -⟩ := image_pre
  simp only [wTables, List.mem_cons, List.not_mem_nil, or_false] at ht
  have one : ∀ (l : Label) (n : Nat), ProverAsm.Statement.tableAlign l = 1 →
      n % ProverAsm.Statement.tableAlign l = 0 := fun l n h => by rw [h, Nat.mod_one]
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨i1, one _ _ (by decide +kernel)⟩
  · exact ⟨i2, one _ _ (by decide +kernel)⟩
  · exact ⟨i3, one _ _ (by decide +kernel)⟩
  · exact ⟨i4, one _ _ (by decide +kernel)⟩

/-- Bytes in the read-only range are the setup's. -/
theorem bytes_ro {a : BitVec 64} {A : Nat} {bs : List UInt8} (e : a = BitVec.ofNat 64 A) (h : BytesAt mem a bs)
    (h1 : 0xA000 ≤ A) (h2 : A + bs.length ≤ 0xB500) : BytesAt dm a bs := by
  subst e
  exact bytes_still h ⟨by omega, by omega, by omega⟩

theorem word_ro {a : BitVec 64} {A n v : Nat} (e : a = BitVec.ofNat 64 A) (h : ProverAsm.Runtime.WordAt mem a n v)
    (h1 : 0xA000 ≤ A) (h2 : A + n ≤ 0xB500) : ProverAsm.Runtime.WordAt dm a n v := by
  subst e
  exact word_still h ⟨by omega, by omega, by omega⟩

theorem file_at : FileAt wImage dm where
  table t ht := by
    have hr : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ wImage.fixed :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))
    obtain ⟨A, e, h1, h2⟩ := fixed_at hr
    obtain ⟨hb, ha⟩ := mem_tables ht
    exact ⟨bytes_ro e hb (by omega) h2, ha⟩
  part p hp := by
    obtain ⟨-, -, -, -, h5, -, -, -, -, -, -, -⟩ := host_imgs
    obtain rfl := List.mem_singleton.mp hp
    refine bytes_ro (A := 0xB0A0 + 22) (addr_off h5) (fun i hi => ?_) (by decide) (by decide)
    obtain rfl : i = 0 := by
      have hi : i < 1 := hi
      omega
    show mem.get? (addrOf minStackNameLabel + BitVec.ofNat 64 22 + BitVec.ofNat 64 0) = some 0
    rw [addr_off h5, at_ _ 0 (by decide), byt_img (by decide), img, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide)]
    decide
  slot s hs := by
    obtain ⟨h1, -, -, -, -, -, -, h8, -, -, -, -⟩ := host_imgs
    obtain ⟨-, -, -, -, -, i5, -, -⟩ := image_pre
    obtain ⟨-, -, -, w3, w4, -, -, -⟩ := worker_pre
    obtain ⟨-, -, -, -, -, -, -, -, -, ⟨w0, -, -⟩, -⟩ := setup_pre
    change s ∈ wSlots at hs
    simp only [wSlots, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact word_ro (addr_off h1) w0 (by decide) (by decide)
    · exact word_ro (addr_off h8) i5 (by decide) (by decide)
    · exact word_ro (addr_off host_startVtable) w3 (by decide) (by decide)
    · exact word_ro (addr_off host_handleVtable) w4 (by decide) (by decide)
  jump j hj i hi := by
    obtain ⟨-, -, h3, -, -, -, -, -, -, -, -, -⟩ := host_imgs
    obtain rfl := List.mem_singleton.mp hj
    obtain rfl : i = 0 := by
      have hi : i < 1 := hi
      omega
    have h0 : (0#32).signExtend 64 = 0#64 := by decide
    refine ⟨0#32, ?_, (congrArg (fun x ↦ addrOf ".LCPI1071_0" + x) h0).trans (BitVec.add_zero _)⟩
    refine word_ro (A := 0xB070 + 4 * 0) (addr_off h3) ?_ (by decide) (by decide)
    show ProverAsm.Runtime.WordAt mem (addrOf ".LCPI1071_0" + BitVec.ofNat 64 (4 * 0)) 4 0
    rw [addr_off (o := 4 * 0) h3]
    exact word 0xB070 4 0 (by decide) (by decide) (by decide)

theorem scratch_off : ScratchDtpoff 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := host_imgs
  exact h11.symm

theorem cxa_linked : CxaThreadAtexitLinked := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := setup_pre
  exact (h (Nat.le_refl 2)).1

theorem loader_at : LoaderAt wImage 0 mE where
  got l hl := by
    obtain ⟨A, e, h1, h2⟩ := got_at hl
    exact word_ro e (slot_word (slot_mem l hl)) (by omega) (by omega)
  weak _ hl := absurd hl List.not_mem_nil
  tls l hl := by
    obtain ⟨-, -, -, -, -, -, -, -, h9, -, -, -⟩ := host_imgs
    change l ∈ wTls at hl
    simp only [wTls, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · rw [host_hooksIdx]
      exact word_ro (A := 0xB048) (by decide) (word 0xB048 8 0 (by decide) (by decide) (by decide)) (by decide)
        (by decide)
    · rw [host_currentIdx]
      exact word_ro (A := 0xB348) (by decide) (word 0xB348 8 0 (by decide) (by decide) (by decide)) (by decide)
        (by decide)
    · rw [h9]
      exact word_ro (A := 0xB368) (by decide) (word 0xB368 8 0 (by decide) (by decide) (by decide)) (by decide)
        (by decide)
  scratch := scratch_off
  cxa := cxa_linked

/-- A byte below the heap, or in the thread's block, is off the run. -/
theorem off_run {q : BitVec 64} (h : q.toNat < 0x10000000 ∨ 0x30000000 ≤ q.toNat ∧ q.toNat < 0x31000000) :
    OffRun σ0 stackE 1 argR 0#64 0 mE q := by
  refine ⟨not_own (by omega), (fun _ hb => nomatch hb), ?_⟩
  rintro (hq | hq | hq | hq)
  · unfold argR at hq
    omega
  · have := out_at hq
    omega
  · exact no_buf hq
  · have := stack_at hq
    omega

theorem held_apart : HeldApart wImage σ0 tbE stackE 1 argR 0#64 0 mE where
  held r hr := by
    obtain ⟨A, e, h1, h2, -⟩ := all_at hr
    rw [e]
    refine ⟨dm_mapped (by omega), fun q hq => off_run ?_⟩
    have := rgN hq (by omega)
    omega
  cells r hr := by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    obtain ⟨A, e, h1, h2⟩ := cell_at hl
    dsimp only
    rw [e]
    refine ⟨dm_mapped (by omega), fun q hq => off_run ?_⟩
    have := rgN hq (by omega)
    omega
  cellsNoWrap r hr := by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    obtain ⟨A, e, h1, h2⟩ := cell_at hl
    dsimp only
    unfold NoWrap
    rw [e, nat_ofNat (by omega)]
    omega
  cellsGot r hr := by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    obtain ⟨A, e, h1, h2⟩ := cell_at hl
    dsimp only
    rw [e]
    refine gotApart_of fun q hq => ?_
    have := rgN hq (by omega)
    omega
  cellsOff r hr c hc q hq hq' := by
    obtain ⟨A, e, h1, h2, -⟩ := all_at hr
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
    obtain ⟨B, e', h3, h4⟩ := cell_at hl
    rw [e] at hq
    change InRange (tbE + addrOf l.1) l.2 q at hq'
    rw [e'] at hq'
    have := rgN hq (by omega)
    have := rgN hq' (by omega)
    omega
  cellsApart a ha b hb hab q hq hq' := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := host_imgs
    have c1 : tbE + addrOf scratchDtpoffLabel = BitVec.ofNat 64 0x30000000 := by rw [h11]; decide
    have c2 : tbE + addrOf workerIdDtpoffLabel = BitVec.ofNat 64 0x30000080 := by rw [host_wid]; decide
    have c3 : tbE + addrOf inTaskDtpoffLabel = BitVec.ofNat 64 0x30000090 := by rw [host_inTask]; decide
    have c4 : tbE + addrOf spawnHooksDtpoffLabel = BitVec.ofNat 64 0x300000C8 := by rw [host_spawnHooks]; decide
    change a ∈ wLocals at ha
    change b ∈ wLocals at hb
    simp only [wLocals, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab
      | (dsimp only at hq hq'
         simp only [c1, c2, c3, c4] at hq hq'
         have := rgN hq (by decide)
         have := rgN hq' (by decide)
         omega)

theorem first_state : FirstState wImage tbE dm where
  once o ho := by
    change o ∈ [(topologyLabel, 16), (poolLabel, 8)] at ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · show ProverAsm.Runtime.WordAt dm (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3
      rw [addr_off (A := 0x8000) host_topo]
      refine wordAt_of_digits (by decide) fun i hi => ?_
      have e := nat_add (A := 0x8000 + 16) (i := i) (by omega)
      rw [dm_get, e, ite_eq_left (by omega), bytE, ite_eq_right (by omega)]
      have hc : ∀ i < 4, (if 0x8000 + 16 + i = 0x8010 then 3 else byt (0x8000 + 16 + i)) =
          UInt8.ofNat (3 / 256 ^ i) := by decide +kernel
      rw [hc i hi]
    · show ProverAsm.Runtime.WordAt dm (addrOf poolLabel + BitVec.ofNat 64 8) 4 3
      rw [addr_off (A := 0x8800) host_pool]
      exact word_still (word 0x8808 4 3 (by decide) (by decide) (by decide)) ⟨by decide, by decide, by decide⟩
  panic := by
    unfold NoPanic
    rw [host_panic]
    exact word_still (A := 0x9800) (word 0x9800 8 0 (by decide) (by decide) (by decide))
      ⟨by decide, by decide, by decide⟩
  std := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := setup_pre
    refine stdUsable_frame rfl (h (Nat.le_refl 2)).2.2.1 fun p hp => ?_
    unfold StdByte at hp
    exact dm_same (by omega) (by omega)
  random := by
    have e1 : (Kraken.label! hrkAvail).toBitVec = 0x9338#64 := host_avail
    have e2 : (Kraken.label! hrkInsecure).toBitVec = 0x9339#64 := host_insecure
    have e3 : (Kraken.label! hrkDevice).toBitVec = 0x9330#64 := host_device
    unfold RandomStatics
    rw [e1, e2, e3]
    exact ⟨⟨0, by decide, word_still (A := 0x9338) (word 0x9338 1 0 (by decide) (by decide) (by decide))
        ⟨by decide, by decide, by decide⟩⟩,
      ⟨0, by decide, word_still (A := 0x9339) (word 0x9339 1 0 (by decide) (by decide) (by decide))
        ⟨by decide, by decide, by decide⟩⟩,
      .inl (word_still (A := 0x9330) (word 0x9330 4 3 (by decide) (by decide) (by decide))
        ⟨by decide, by decide, by decide⟩)⟩
  inTask := by
    rw [host_inTask, show tbE + 0x90#64 = BitVec.ofNat 64 0x30000090 by decide]
    exact word_still (word 0x30000090 1 0 (by decide) (by decide) (by decide)) ⟨by decide, by decide, by decide⟩
  worker := by
    rw [host_wid, show tbE + 0x80#64 = BitVec.ofNat 64 0x30000080 by decide]
    exact word_still (word 0x30000080 8 0 (by decide) (by decide) (by decide)) ⟨by decide, by decide, by decide⟩

/-- **The loaded image of the witness.** -/
theorem loaded : LoadedImage wImage σ0 tbE 0 stackE 1 argR 0#64 0 mE :=
  ⟨link_ok, file_at, loader_at, held_apart, first_state⟩

/-- **The runtime and the image at one state**, at common witnesses, for each stack `Sw` of the workers. -/
theorem runtime_image (Sw : Nat) : RuntimeImage wImage 64 Sw stackE 1 argR σ0.own 0#64 0 mE :=
  ⟨wrt 64, σ0, tbE, widCell, 0, ⟨runtimeContracts_hold (Nat.le_refl 64) Sw, rtPreE, rfl⟩, loaded⟩

/-! ## The input and the output -/

/-- The program: one `XOR` of the cell at the frame's start. -/
def wProg : LeanVM.Semantics.LeanIsaProgram where
  logSize := 0
  logSize_le := Nat.zero_le _
  instructions _ := .xor (LeanVM.Parameters.g ^ 0) (LeanVM.Parameters.g ^ 0) (LeanVM.Parameters.g ^ 0)

/-- The input: the program, no hint, no stream, a public input of zeros, the rate `1/2`. -/
def wInput : ProverAsm.Statement.Input where
  prog := wProg
  adv := ⟨0, [], []⟩
  input := ⟨fun _ ↦ 0⟩
  rho := 1

/-- The areas: one instruction record of twelve zero words. -/
def wAreas : Areas where
  instructions := [zeros 12]
  hints := []
  armSizes := []
  names := []
  streams := []
  entries := []
  values := []

theorem encodes : Encodes wInput wAreas := by
  have hnil : ∀ {α β : Type} (r : α → β → Prop), AllPairs r [] [] := fun _ =>
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  refine ⟨⟨?_, fun i h h' => ?_⟩, ⟨[], List.Perm.refl _, List.Pairwise.nil, hnil _, rfl⟩,
    fun _ h => absurd h List.not_mem_nil, hnil _, rfl, rfl⟩
  · simp [wInput, wProg, wAreas]
  · obtain rfl : i = 0 := by
      have h : i < 1 := h
      omega
    simp only [List.getElem_map]
    exact ⟨0, 0, 0, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, rfl⟩

/-- **Words of the input's memory**, from their bytes. -/
theorem args_at (o : Nat) (ws : List Nat) (R : BitVec 64 → Prop) (ho : o + 8 * ws.length ≤ 0x400)
    (hw : ∀ i (h : i < ws.length), ws[i] < 256 ^ 8 ∧
      ∀ k < 8, argByte (o + 8 * i + k) = UInt8.ofNat (ws[i] / 256 ^ k % 256))
    (hR : ∀ p : BitVec 64, 0x28000000 + o ≤ p.toNat → p.toNat < 0x28000000 + o + 8 * ws.length → R p) :
    WordsAt R dm (BitVec.ofNat 64 (0x28000000 + o)) ws := by
  have e : ∀ i k, i < ws.length → k < 8 →
      (BitVec.ofNat 64 (0x28000000 + o) + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k).toNat =
        0x28000000 + o + 8 * i + k := fun i k hi hk => by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact nat_ofNat (by omega)
  have h8 : ∀ {v k : Nat}, k < (leBytes 8 v).length → k < 8 := fun h => by
    simpa [leBytes] using h
  refine ⟨by rw [nat_ofNat (by omega)]; omega, fun i hi => ⟨(hw i hi).1, fun k hk => ?_, fun k hk => ?_⟩⟩
  · have hk8 := h8 hk
    have ei := e i k hi hk8
    refine (dm_arg (p := BitVec.ofNat 64 (0x28000000 + o) + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k)
      (by omega) (by omega)).trans (congrArg some ?_)
    rw [ei, show 0x28000000 + o + 8 * i + k - 0x28000000 = o + 8 * i + k by omega, (hw i hi).2 k hk8]
    simp [leBytes]
  · have hk8 := h8 hk
    have ei := e i k hi hk8
    exact hR (BitVec.ofNat 64 (0x28000000 + o) + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k) (by omega) (by omega)

theorem input_at : InputAt argR dm (BitVec.ofNat 64 0x28000000) wInput := by
  have none_words : ∀ ws, ProverAsm.Statement.WordArea argR dm 0 0 ws := fun _ =>
    ⟨by decide, fun h => absurd rfl h⟩
  refine ⟨by decide, by decide, by decide, wAreas, 0x28000200, 0, 0, 0, 0, 0, 0, 0, encodes,
    args_at 0 _ _ (by decide +kernel) (by decide +kernel) fun _ h1 h2 =>
      ⟨h1, Nat.lt_of_lt_of_le h2 (by decide +kernel)⟩,
    ⟨by decide, fun _ => ⟨by decide, by decide,
      args_at 0x200 _ _ (by decide +kernel) (by decide +kernel) fun _ h1 h2 =>
        ⟨Nat.le_trans (by decide) h1, Nat.lt_of_lt_of_le h2 (by decide +kernel)⟩⟩⟩,
    none_words _, none_words _, ⟨by decide +kernel, fun h => absurd rfl h⟩, none_words _, none_words _, none_words _,
    none_words _⟩

theorem output_at : OutputAt dm (BitVec.ofNat 64 0x28000300) 0#64 0 1 :=
  ⟨by decide, by decide, args_at 0x300 [0, 0] _ (by decide) (by decide +kernel) fun _ _ _ => trivial,
    dm_mapped (A := 0x28000310) (n := 16) (by decide), fun h => absurd rfl h⟩

/-! ## The entry -/

/-- The return address: the witness host's dispatch site. -/
def retE : Int64 := 0x600000

theorem ret_at : BytesAt dm (BitVec.ofNat 64 0x40000008)
    (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retE.toBitVec)) := by
  refine bytes_still (fun i hi => ?_) ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hi : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
  rw [at_ _ i (by omega)]
  have hc : ∀ i (h : i < (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retE.toBitVec)).length),
      byt (0x40000008 + i) = (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retE.toBitVec))[i] := by
    decide +kernel
  exact congrArg some (hc i _)

/-- **One entry state for all clauses**: the input, the output, the stack, the runtime's contracts and precondition, and
the loaded image, on one host and one memory. -/
theorem entry_witness (Sw : Nat) : EntryImagePre wImage 64 Sw stackE 1 wInput argR σ0.own 0#64 0 mE retE := by
  refine ⟨input_at, output_at, ⟨by decide, by decide, dm_mapped (A := 0x3FFFC008) (n := 0x4008) (by decide)⟩,
    by decide, rfl, ret_at, runtime_image Sw, fun p hp => ?_, fun p hp => ?_, fun p hp => absurd hp no_buf,
    fun p hp => ?_, fun p hp _ => ?_⟩
  · unfold argR at hp
    refine ⟨fun h => ?_, no_buf, fun h => ?_, not_own (by omega)⟩
    · have := out_at h
      omega
    · have := stack_at h
      omega
  · have hp := out_at hp
    refine ⟨no_buf, fun h => ?_, not_own (by omega)⟩
    have := stack_at h
    omega
  · have hp : 2 ^ 62 ≤ p.toNat := hp.1
    show (dm.get? p).isNone = true
    rw [dm_get, ite_eq_right (by omega)]
    rfl
  · show (dm.get? p).isNone = true
    rw [dm_get, ite_eq_right (by omega)]
    rfl

/-- **A closed start of `EntryPre`**, the statement's own. -/
theorem entryPre_witness (Sw : Nat) : EntryPre 64 Sw stackE 1 wInput argR σ0.own 0#64 0 mE retE :=
  (entry_witness Sw).entryPre

end

#guard_axioms runtime_image
#guard_axioms entry_witness
#guard_axioms entryPre_witness

end ProverAsm.Witness.EntryLoaded
