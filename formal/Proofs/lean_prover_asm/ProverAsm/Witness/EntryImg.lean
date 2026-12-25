module

public import ProverAsm.Witness.EntryImg.Mem

/-!
# The entries' image premise holds on both paths (`EntryImg`)

`EntryImg` (`Bridge.ProverAsm.StatementX64.Image`) is the end statements' premise on the loaded image, the statics and
the live heap at a call of an entry. It holds, with every clause, on the two memories of `EntryImg/Mem.lean`, for a call
with an input, an output buffer and any `n ≤ 2 ^ 30` bytes of stack:

- `entryImg_fresh`: the pool is not initialized (`PoolUninit`), and no static has changed since the program was loaded;
- `entryImg_ready`: the pool is between two dispatches (`PoolReady`), of one worker, the dispatcher, its blocks live
  heap blocks; every other static has not changed.

The statics' memory is `MJ r`: the dispatcher's thread-local cells, and on the ready path the pool's memory.
`staticsOk_least`: no smaller memory meets `StaticsOk` at these states, whatever pool, worker count and scratches one
names there (the memory determines them).

The labels are any that meet `LabelPlan`; `EntryImg/Host.lean`'s host has some (`labelPlan`).
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge XmssAsm.Witness ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.X64 ProverAsm.Statement.TranscriptTier ProverAsm.Witness.Commit

/-! ## The call and the runtime's state -/

/-- **The entry state**: the input's struct at RDI, the output's at RSI, RSP `8` modulo `16`, the direction
flag clear. -/
def mJ [Kraken.Labels] (r : Bool) : MachineData where
  regs := { rsp := 0x80000008, rdi := 0x5100000, rsi := 0x5000000 }
  dmem := mem r

/-- The input's bytes: its struct and its instruction record. -/
def RJ (p : BitVec 64) : Prop := InRange inpJ 192 p ∨ InRange insJ 96 p

/-- **The runtime's state**: it owns the heap, nothing live, on the fresh path; on the ready path the pool's two blocks
are live and not its own. -/
def σJ : Bool → RtState
  | false => ⟨fun p ↦ 0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000, []⟩
  | true => ⟨fun p ↦ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000) ∧ ¬ InRange poolJ poolBytes p ∧
      ¬ InRange wpJ (workerBytes * 1) p, [(poolJ, poolBytes), (wpJ, workerBytes * 1)]⟩

/-- The live blocks' bytes. -/
def LvJ (r : Bool) (p : BitVec 64) : Prop := ∃ b ∈ (σJ r).live, InRange b.1 b.2 p

/-- The dispatcher's scratch: empty, its pointer Rust's dangling `0x40`. -/
abbrev lineJ : BitVec 64 × Nat := (BitVec.ofNat 64 0x40, 0)

/-- The one worker's scratch, the dispatcher's. -/
def scJ : ProverAsm.Statement.Commit.X64.Scratches := ⟨fun _ ↦ tb0, 0, fun _ ↦ lineJ⟩

/-- **The statics' memory**: the dispatcher's thread-local cells, and on the ready path the pool's memory. -/
def MJ [Kraken.Labels] (r : Bool) (p : BitVec 64) : Prop :=
  TlsCells tb0 cell0 0 p ∨ (r = true ∧ PoolMem poolJ wpJ 1 (mem r) p)

/-! ## Windows -/

theorem own_win {r : Bool} {p : BitVec 64} (h : (σJ r).own p) : 0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000 := by
  cases r with
  | false => exact h
  | true => exact h.1

theorem live_reg {r : Bool} {b : BitVec 64 × Nat} (hb : b ∈ (σJ r).live) :
    0x10000080 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x10000338 := by
  cases r with
  | false => exact absurd hb List.not_mem_nil
  | true =>
    rcases List.mem_cons.1 hb with rfl | hb
    · decide
    · obtain rfl := List.mem_singleton.1 hb
      decide

theorem live_win {r : Bool} {p : BitVec 64} (h : LvJ r p) : 0x10000080 ≤ p.toNat ∧ p.toNat < 0x10000338 := by
  obtain ⟨b, hb, hp⟩ := h
  exact inRange_win (live_reg hb) (by decide) hp

/-- No live block holds a byte of the runtime's. -/
theorem live_not_own {r : Bool} {p : BitVec 64} (h : LvJ r p) : ¬ (σJ r).own p := by
  obtain ⟨b, hb, hp⟩ := h
  cases r with
  | false => exact absurd hb List.not_mem_nil
  | true =>
    intro ho
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ho.2.1 hp
    · obtain rfl := List.mem_singleton.1 hb
      exact ho.2.2 hp

theorem rj_win {p : BitVec 64} (h : RJ p) : 0x5100000 ≤ p.toNat ∧ p.toNat < 0x5100160 := by
  rcases h with h | h
  · have := (inRange_lit_iff (a := 0x5100000) (n := 192) (by decide)).1 h
    omega
  · have := (inRange_lit_iff (a := 0x5100100) (n := 96) (by decide)).1 h
    omega

theorem out_win {p : BitVec 64} (h : InRange outJ 32 p) : 0x5000000 ≤ p.toNat ∧ p.toNat < 0x5000020 :=
  (inRange_lit_iff (a := 0x5000000) (n := 32) (by decide)).1 h

theorem buf_win {unit : Nat} (hu : unit = 1 ∨ unit = 8) {p : BitVec 64} (h : InRange bufJ (unit * 1) p) :
    0x5200000 ≤ p.toNat ∧ p.toNat < 0x5200008 := by
  have hn : unit * 1 ≤ 8 := by omega
  have := (inRange_lit_iff (a := 0x5200000) (n := unit * 1) (by omega)).1 h
  omega

/-- `n` bytes below RSP. -/
theorem toNat_rspSub {n : Nat} (hn : n ≤ 2 ^ 30) : (rspJ - BitVec.ofNat 64 n).toNat = 0x80000008 - n := by
  have hr : rspJ.toNat = 0x80000008 := by decide
  have key : ∀ x : BitVec 64, n ≤ x.toNat → (x - BitVec.ofNat 64 n).toNat = x.toNat - n := fun x hx ↦ by
    have hx' : n < 2 ^ 64 := lt_of_le_of_lt hx x.isLt
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx']; exact hx),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx']
  exact (key rspJ (by rw [hr]; omega)).trans (by rw [hr])

theorem stk_win {n : Nat} (hn : n ≤ 2 ^ 30) {p : BitVec 64} (h : InRange (rspJ - BitVec.ofNat 64 n) (n + 8) p) :
    0x40000000 ≤ p.toNat ∧ p.toNat < 0x80000010 :=
  inRange_win (hi := 0x80000010) (by rw [toNat_rspSub hn]; omega) (by decide) h

/-- The call's objects: its input, output's struct, buffer and stack. -/
theorem callObj_win [Kraken.Labels] {r : Bool} {n unit : Nat} (hn : n ≤ 2 ^ 30) (hu : unit = 1 ∨ unit = 8)
    {p : BitVec 64} (h : CallObjects (mJ r) n unit RJ bufJ 1 p) :
    (0x5000000 ≤ p.toNat ∧ p.toNat < 0x5200008) ∨ (0x40000000 ≤ p.toNat ∧ p.toNat < 0x80000010) := by
  rcases h with h | h | h | h
  · have := rj_win h
    omega
  · have := out_win h
    omega
  · have := buf_win hu h
    omega
  · exact .inr (stk_win hn h)

theorem tables_ne : Build.X64.gPowTablesLabel ≠ topologyLabel ∧ Build.X64.gPowTablesLabel ≠ poolLabel := by
  decide +kernel

theorem panic_ne : globalPanicCountLabel ≠ topologyLabel ∧ globalPanicCountLabel ≠ poolLabel := by
  decide +kernel

theorem dlog_ne : Build.X64.dlogTableLabel ≠ topologyLabel ∧ Build.X64.dlogTableLabel ≠ poolLabel := by
  decide +kernel

/-- `SCRATCH`'s cell is the thread-local block's start. -/
theorem scratch_at (j : Nat) : scratchCell tb0 0 + BitVec.ofNat 64 j = tb0 + BitVec.ofNat 64 j :=
  congrArg (· + BitVec.ofNat 64 j) (show scratchCell tb0 0 = tb0 by decide)

section
variable [Kraken.Labels]

theorem gotApart_win (P : LabelPlan) {a : BitVec 64} {n : Nat} (hn : a.toNat + n ≤ 2 ^ 62)
    (h : a.toNat + n ≤ 0xA000 ∨ 0xA068 ≤ a.toNat) : GotApart a n :=
  gotApart_at P.got (le_trans hn (by decide)) (by decide) (by omega)

/-- The dispatcher's thread-local cells are in its block. -/
theorem tlsCells_win (P : LabelPlan) {p : BitVec 64} (h : TlsCells tb0 cell0 0 p) :
    0x30000000 ≤ p.toNat ∧ p.toNat < 0x30000100 := by
  unfold TlsCells keysCell spawnHooksCell scratchCell at h
  rw [P.inTask, P.keys, P.spawnHooks] at h
  rcases h with h | h | h | h | h
  · exact inRange_win (hi := 0x30000100) (by decide) (by decide) h
  · exact inRange_win (hi := 0x30000100) (by decide) (by decide) h
  · exact inRange_win (hi := 0x30000100) (by decide) (by decide) h
  · exact inRange_win (hi := 0x30000100) (by decide) (by decide) h
  · exact inRange_win (hi := 0x30000100) (by decide) (by decide) h

/-- A word of the thread-local block. -/
theorem tlsWord {r : Bool} (j n v : Nat) (hj : j + n ≤ 256)
    (hv : ((List.range n).map fun i ↦ (tlsBlock.getD (j + i) 0).toNat * 256 ^ i).sum = v) :
    ProverAsm.Runtime.WordAt (mem r) (tb0 + BitVec.ofNat 64 j) n v := by
  have hl : j + n ≤ tlsBlock.length := le_trans hj (by decide +kernel)
  exact ⟨mapped_at hold_tb j n hl, (wordOf_at hold_tb j n hl).trans hv⟩

/-- The one worker's `Once` word is not `0`: the dispatcher runs its claims itself. -/
theorem once_ne {r : Bool} : ¬ ProverAsm.Runtime.WordAt (mem r) (onceAddr wpJ 0) 4 0 := by
  rintro ⟨-, hz⟩
  have h : ((List.range 4).map fun i ↦ (workersBytes.getD (8 + i) 0).toNat * 256 ^ i).sum = 0 :=
    (wordOf_at (hold_wp (r := r)) 8 4 (by decide +kernel)).symm.trans hz
  exact absurd h (by decide +kernel)

/-- The pool's memory: the `Pool` and its workers' array. -/
theorem poolMem_cases {r : Bool} {q : BitVec 64} (h : PoolMem poolJ wpJ 1 (mem r) q) :
    InRange poolJ poolBytes q ∨ InRange wpJ (workerBytes * 1) q := by
  rcases h with h | h | ⟨i, hi, hz, -⟩
  · exact .inl h
  · exact .inr h
  · obtain rfl : i = 0 := by omega
    exact absurd hz once_ne

theorem poolMem_live {r : Bool} {q : BitVec 64} (h : PoolMem poolJ wpJ 1 (mem r) q) : LvJ true q := by
  rcases poolMem_cases h with h | h
  · exact ⟨_, List.mem_cons_self, h⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩

/-- The statics' memory is in the thread-local block or, on the ready path, in the pool's blocks. -/
theorem mj_win (P : LabelPlan) {r : Bool} {p : BitVec 64} (h : MJ r p) :
    (0x30000000 ≤ p.toNat ∧ p.toNat < 0x30000100) ∨ (0x10000080 ≤ p.toNat ∧ p.toNat < 0x10000338) :=
  Or.imp (tlsCells_win P) (fun h ↦ live_win (poolMem_live h.2)) h

/-! ## The image -/

theorem ro_reg (P : LabelPlan) {r : Bool} {a : BitVec 64 × Nat} (ha : a ∈ tableRegions proverRodata) :
    (0x1000000 ≤ a.1.toNat ∧ a.1.toNat + a.2 ≤ 0x2000000) ∧ Mapped (mem r) a.1 a.2 := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (rodata_mem t ht)
  have h1 := roSecs_length
  have h2 := roSecs_size _ (List.getElem_mem hj)
  have hn := toNat_lit (n := roAddr j) (by unfold roAddr; omega)
  show (0x1000000 ≤ (addrOf roSecs[j].1).toNat ∧ (addrOf roSecs[j].1).toNat + roSecs[j].2.length ≤ 0x2000000) ∧
    Mapped (mem r) (addrOf roSecs[j].1) roSecs[j].2.length
  rw [P.ro j hj, hn]
  refine ⟨?_, mapped_of (hold_ro hj) _ (le_refl _)⟩
  unfold roAddr
  omega

theorem rel_reg (P : LabelPlan) {r : Bool} {a : BitVec 64 × Nat} (ha : a ∈ relroRegions proverRelro) :
    (0x2000000 ≤ a.1.toNat ∧ a.1.toNat + a.2 ≤ 0x2200000) ∧ Mapped (mem r) a.1 a.2 := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  have h1 := relro_length
  have h2 := relro_size _ (List.getElem_mem hj)
  have hn := toNat_lit (n := relAddr j) (by unfold relAddr; omega)
  show (0x2000000 ≤ (addrOf proverRelro[j].1).toNat ∧
      (addrOf proverRelro[j].1).toNat + (proverRelro[j].2.map RelroItem.size).sum ≤ 0x2200000) ∧
    Mapped (mem r) (addrOf proverRelro[j].1) (proverRelro[j].2.map RelroItem.size).sum
  have hm : Mapped (mem r) (BitVec.ofNat 64 (relAddr j)) (proverRelro[j].2.map RelroItem.size).sum :=
    mapped_of (hold_rel hj) _ (by rw [length_relBytes])
  rw [P.rel j hj, hn]
  refine ⟨?_, hm⟩
  unfold relAddr
  omega

/-- A static's region is in `[0x8000, 0xE000)`, off the GOT slots. -/
theorem dat_reg (P : LabelPlan) {r : Bool} {a : BitVec 64 × Nat} (ha : a ∈ relroRegions proverData) :
    (0x8000 ≤ a.1.toNat ∧ a.1.toNat + a.2 ≤ 0xE000) ∧ (a.1.toNat + a.2 ≤ 0xA000 ∨ 0xA068 ≤ a.1.toNat) ∧
      Mapped (mem r) a.1 a.2 := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  obtain ⟨i, hi, rfl⟩ := mem_dat ht
  obtain ⟨h1, h2, h3⟩ := dat_bounds i hi
  have hn := toNat_lit (n := datAddr i) (by omega)
  show (0x8000 ≤ (addrOf (dat i).1).toNat ∧ (addrOf (dat i).1).toNat + datSize i ≤ 0xE000) ∧
    ((addrOf (dat i).1).toNat + datSize i ≤ 0xA000 ∨ 0xA068 ≤ (addrOf (dat i).1).toNat) ∧
    Mapped (mem r) (addrOf (dat i).1) (datSize i)
  rw [P.dat i hi, hn]
  exact ⟨⟨h1, h2⟩, h3, mapped_of (hold_dat hi) _ (by rw [length_staticBytes hi])⟩

theorem tls_reg (P : LabelPlan) {r : Bool} {a : BitVec 64 × Nat} (ha : a ∈ tlsIndexRegions (tlsIndexSyms.map addrOf)) :
    (0x2200000 ≤ a.1.toNat ∧ a.1.toNat + a.2 ≤ 0x2200090) ∧ Mapped (mem r) a.1 a.2 := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hb
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
  have h1 := tls_length
  have hn := toNat_lit (n := tlsAddr j) (by unfold tlsAddr; omega)
  show (0x2200000 ≤ (addrOf tlsIndexSyms[j]).toNat ∧ (addrOf tlsIndexSyms[j]).toNat + 16 ≤ 0x2200090) ∧
    Mapped (mem r) (addrOf tlsIndexSyms[j]) 16
  have hm : Mapped (mem r) (BitVec.ofNat 64 0x2200000 + BitVec.ofNat 64 (16 * j)) 16 :=
    mapped_at hold_tls (16 * j) 16 (by rw [List.length_replicate]; omega)
  rw [P.tls j hj, hn]
  refine ⟨?_, ?_⟩
  · unfold tlsAddr
    omega
  · unfold tlsAddr
    rw [BitVec.ofNat_add]
    exact hm

/-- Every region of the image: in `[0x8000, 0x2200090)`, off the GOT slots, and mapped. -/
theorem img_reg (P : LabelPlan) {r : Bool} {a : BitVec 64 × Nat} (ha : a ∈ imageRegions) :
    (0x8000 ≤ a.1.toNat ∧ a.1.toNat + a.2 ≤ 0x2200090) ∧ (a.1.toNat + a.2 ≤ 0xA000 ∨ 0xA068 ≤ a.1.toNat) ∧
      Mapped (mem r) a.1 a.2 := by
  simp only [imageRegions, List.mem_append] at ha
  rcases ha with ((h | h) | h) | h
  · obtain ⟨h1, hm⟩ := tls_reg P (r := r) h
    exact ⟨by omega, by omega, hm⟩
  · obtain ⟨h1, hm⟩ := ro_reg P (r := r) h
    exact ⟨by omega, by omega, hm⟩
  · obtain ⟨h1, hm⟩ := rel_reg P (r := r) h
    exact ⟨by omega, by omega, hm⟩
  · obtain ⟨h1, h2, hm⟩ := dat_reg P (r := r) h
    exact ⟨by omega, h2, hm⟩

/-- A byte of the image. -/
theorem img_win (P : LabelPlan) {p : BitVec 64} (h : InRegions imageRegions p) :
    0x8000 ≤ p.toNat ∧ p.toNat < 0x2200090 := by
  obtain ⟨a, ha, hp⟩ := h
  exact inRange_win (img_reg P (r := false) ha).1 (by decide) hp

/-- The statics' regions, as addresses and sizes. -/
theorem data_regions (P : LabelPlan) :
    relroRegions proverData = (List.range 15).map fun i ↦ (BitVec.ofNat 64 (datAddr i), datSize i) := by
  have hl : (relroRegions proverData).length = 15 := (List.length_map _).trans data_length
  apply List.ext_getElem
  · rw [hl, List.length_map, List.length_range]
  · intro i h1 h2
    have hi : i < proverData.length := by rw [data_length, ← hl]; exact h1
    have e : proverData[i] = dat i := by simp [dat, List.getD_eq_getElem?_getD, hi]
    have hr : (relroRegions proverData)[i] = (addrOf proverData[i].1, (proverData[i].2.map RelroItem.size).sum) :=
      List.getElem_map _
    rw [hr, e, P.dat i (hl ▸ h1), List.getElem_map, List.getElem_range]
    rfl

/-- The five thread-locals' offsets and sizes, as numbers. -/
theorem tlsCellOffs_eq (P : LabelPlan) : tlsCellOffs =
    ([(0, 40), (0x40, 8), (0x60, 1), (0x80, 24), (0xA0, 16)] : List (Nat × Nat)).map fun r ↦
      (BitVec.ofNat 64 r.1, r.2) := by
  have hk : addrOf keysDtpoffLabel = BitVec.ofNat 64 0x80 := P.keys
  have hs : addrOf spawnHooksDtpoffLabel = BitVec.ofNat 64 0xA0 := P.spawnHooks
  show [(addrOf scratchDtpoffLabel, 40), (addrOf workerIdDtpoffLabel, 8), (addrOf inTaskDtpoffLabel, 1),
    (addrOf keysDtpoffLabel, 24), (addrOf spawnHooksDtpoffLabel, 16)] = _
  rw [P.scratch, P.workerId, P.inTask, hk, hs]
  rfl

/-- **The thread-locals are apart in their block.** -/
theorem tlsApart (P : LabelPlan) :
    tlsCellOffs.Pairwise fun a b ↦ ∀ p, InRange a.1 a.2 p → ¬ InRange b.1 b.2 p := by
  rw [tlsCellOffs_eq P, List.pairwise_map]
  have h : ([(0, 40), (0x40, 8), (0x60, 1), (0x80, 24), (0xA0, 16)] : List (Nat × Nat)).Pairwise fun a b ↦
      a.1 + a.2 ≤ b.1 ∧ b.1 + b.2 ≤ 2 ^ 62 := by decide
  refine h.imp fun {a b} ⟨h0, h3⟩ p ha hb ↦ ?_
  have h1 := (inRange_lit_iff (a := a.1) (n := a.2) (by omega)).1 ha
  have h2 := (inRange_lit_iff (a := b.1) (n := b.2) h3).1 hb
  omega

theorem sectionsApart (P : LabelPlan) : ImageSectionsApart := by
  have hd : ∀ {p}, InRegions (relroRegions proverData) p → 0x8000 ≤ p.toNat ∧ p.toNat < 0xE000 := fun ⟨_, ha, hp⟩ ↦
    inRange_win (dat_reg P (r := false) ha).1 (by decide) hp
  have hr : ∀ {p}, InRegions (relroRegions proverRelro) p → 0x2000000 ≤ p.toNat ∧ p.toNat < 0x2200000 :=
    fun ⟨_, ha, hp⟩ ↦ inRange_win (rel_reg P (r := false) ha).1 (by decide) hp
  refine ⟨fun p hp hq ↦ ?_, fun p hp hq ↦ ?_, ?_, tlsApart P⟩
  · obtain ⟨a, ha, hpa⟩ := hp
    have h1 := inRange_win (ro_reg P (r := false) ha).1 (by decide) hpa
    obtain ⟨b, hb, hpb⟩ := hq
    rcases List.mem_append.1 hb with hb | hb
    · have h2 := hr ⟨b, hb, hpb⟩
      omega
    · have h2 := hd ⟨b, hb, hpb⟩
      omega
  · have h1 := hr hp
    have h2 := hd hq
    omega
  · rw [data_regions P]
    unfold TranscriptTier.Disjoint NoWrap Apart
    decide +kernel

theorem imageSafe (P : LabelPlan) {r : Bool} : ImageSafe (σJ r) (mem r) := by
  refine ⟨fun a ha ↦ ?_, sectionsApart P⟩
  obtain ⟨h1, h2, hm⟩ := img_reg P (r := r) ha
  refine ⟨hm, le_trans h1.2 (by decide), gotApart_win P (le_trans h1.2 (by decide)) h2, fun i hi ↦ ?_⟩
  have e := toNat_byte (a := a.1) (i := i) (hi := 0x2200090) (by omega) (by decide)
  refine ⟨fun h ↦ ?_, fun b hb hin ↦ ?_⟩
  · have := own_win h
    rw [e] at this
    omega
  · have := live_win (r := r) ⟨b, hb, hin⟩
    rw [e] at this
    omega

/-! ## The statics -/

/-- The address of a static, by its label. -/
theorem static_win (P : LabelPlan) {i : Nat} (hi : i < 15) {l : Label} (hl : (dat i).1 = l) :
    (addrOf l).toNat = datAddr i := by
  have h := dat_bounds i hi
  rw [← hl, P.dat i hi]
  exact toNat_lit (by omega)

theorem hold_tables (P : LabelPlan) {r : Bool} : HoldsAt (mem r) (addrOf Build.X64.gPowTablesLabel)
    (List.replicate 48 0 ++ [3, 0, 0, 0, 0, 0, 0, 0]) :=
  hold_static P (by decide) dat7_eq (.inr tables_ne)

theorem tables_word (P : LabelPlan) {r : Bool} :
    ProverAsm.Runtime.WordAt (mem r) (addrOf Build.X64.gPowTablesLabel + 48#64) 4 3 :=
  ⟨mapped_at (hold_tables P) 48 4 (by decide), (wordOf_at (hold_tables P) 48 4 (by decide)).trans (by decide +kernel)⟩

/-- `TABLES` is not built, so it has no buffers. -/
theorem gPowBlocks_nil (P : LabelPlan) {r : Bool} : Build.X64.gPowBlocks (mem r) = [] := by
  have h : ¬ Build.X64.TablesBuilt (mem r) := fun h ↦
    absurd ((tables_word P (r := r)).2.symm.trans h) (by decide)
  exact ite_eq_right h

theorem gPowTables (P : LabelPlan) {r : Bool} : Build.X64.GPowTablesAt (σJ r) (mem r) := by
  have ha : (addrOf Build.X64.gPowTablesLabel).toNat = 0xBC00 :=
    static_win P (i := 7) (by decide) (congrArg Prod.fst dat7_eq)
  refine ⟨fun i hi h ↦ ?_, mapped_of (hold_tables P) 56 (by decide), ?_, ?_, .inl (tables_word P)⟩
  · have e := toNat_byte (a := addrOf Build.X64.gPowTablesLabel) (i := i) (hi := 0xE000) (by omega) (by decide)
    have := own_win h
    rw [e] at this
    omega
  · show (addrOf Build.X64.gPowTablesLabel).toNat + 56 ≤ 2 ^ 64
    omega
  · show (addrOf Build.X64.gPowTablesLabel).toNat % 8 = 0
    omega

theorem noPanic (P : LabelPlan) {r : Bool} : NoPanic (mem r) := by
  have h : HoldsAt (mem r) (addrOf globalPanicCountLabel) (List.replicate 8 0) :=
    hold_static P (by decide) dat2_eq (.inr panic_ne)
  exact ⟨mapped_of h 8 (by decide), (wordOf_base h 8 (by decide)).trans (by decide +kernel)⟩

/-- The empty scratch. -/
theorem scratchAt {r : Bool} : ScratchAt (mem r) (scratchCell tb0 0) lineJ := by
  have e0 : scratchCell tb0 0 = tb0 + BitVec.ofNat 64 0 := rfl
  have h0 : ProverAsm.Runtime.WordAt (mem r) (scratchCell tb0 0) 8 0 := by
    rw [e0]
    exact tlsWord 0 8 0 (by decide) (by decide +kernel)
  have hm : Mapped (mem r) (scratchCell tb0 0) scratchCellBytes := by
    rw [e0]
    exact mapped_at hold_tb 0 40 (by decide +kernel)
  have h8 := tlsWord (r := r) 8 8 0 (by decide) (by decide +kernel)
  have h16 := tlsWord (r := r) 16 8 0x40 (by decide) (by decide +kernel)
  have h24 := tlsWord (r := r) 24 8 0 (by decide) (by decide +kernel)
  have h32 := tlsWord (r := r) 32 1 1 (by decide) (by decide +kernel)
  rw [← scratch_at] at h8 h16 h24 h32
  refine ⟨h0, h8, h16, ⟨0, h24, le_refl _⟩, ⟨1, h32, .inr rfl⟩, by decide, by unfold NoWrap; decide,
    fun i hi ↦ absurd hi (Nat.not_lt_zero _), hm, by unfold NoWrap; decide⟩

theorem tlsScratch {r : Bool} : TlsScratch (σJ r) 1 (fun _ ↦ tb0) 0 (fun _ ↦ lineJ) (mem r) := by
  intro i hi
  refine ⟨scratchAt, fun h ↦ (Nat.lt_irrefl 0 h).elim, fun j hj hij ↦ absurd (by omega) hij,
    fun p hp ↦ ?_⟩
  have h1 : 0x30000000 ≤ p.toNat ∧ p.toNat < 0x30000100 :=
    inRange_win (a := scratchCell tb0 0) (hi := 0x30000100) (by decide) (by decide) hp
  refine ⟨fun h ↦ ?_, fun h ↦ absurd h (Nat.not_lt_zero _)⟩
  have := own_win h
  omega

/-- `IN_TASK` clear. -/
theorem inTaskWord (P : LabelPlan) {r : Bool} :
    ProverAsm.Runtime.WordAt (mem r) (tb0 + addrOf inTaskDtpoffLabel) 1 0 := by
  rw [P.inTask]
  exact tlsWord 0x60 1 0 (by decide) (by decide +kernel)

theorem keysMapped (P : LabelPlan) {r : Bool} : Mapped (mem r) (keysCell tb0) keysBytes := by
  unfold keysCell
  rw [P.keys]
  exact mapped_at hold_tb 0x80 24 (by decide +kernel)

theorem keysNoWrap (P : LabelPlan) : NoWrap (keysCell tb0) keysBytes := by
  unfold keysCell NoWrap
  rw [P.keys]
  decide

theorem spawnMapped (P : LabelPlan) {r : Bool} : Mapped (mem r) (spawnHooksCell tb0) 16 := by
  unfold spawnHooksCell
  rw [P.spawnHooks]
  exact mapped_at hold_tb 0xA0 16 (by decide +kernel)

theorem spawnNoWrap (P : LabelPlan) : NoWrap (spawnHooksCell tb0) 16 := by
  unfold spawnHooksCell NoWrap
  rw [P.spawnHooks]
  decide

theorem noBlocks (P : LabelPlan) {r : Bool} {p : BitVec 64}
    (h : InRegions (Build.X64.gPowBlocks (mem r)) p) : False := by
  rw [gPowBlocks_nil P] at h
  obtain ⟨a, ha, -⟩ := h
  exact List.not_mem_nil ha

/-! ### Fresh -/

theorem hold_poolF (P : LabelPlan) :
    HoldsAt (mem false) (addrOf poolLabel) [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0] :=
  hold_static P (by decide) dat5_eq (.inl rfl)

/-- The fresh path: `POOL`'s `Once` word is `3`, not initialized. -/
theorem poolUninit (P : LabelPlan) : PoolUninit (mem false) :=
  ⟨3, ⟨mapped_at (hold_poolF P) 8 4 (by decide), (wordOf_at (hold_poolF P) 8 4 (by decide)).trans (by decide +kernel)⟩,
    by decide⟩

/-- **`std`'s private statics are as before the first spawn**: `ENV_LOCK` and `DLSYM` as the image holds them, no spawn
hook, `SPAWN_HOOKS`' state byte the `1` of `.tdata`. -/
theorem stdIdle (P : LabelPlan) : StdIdle tb0 (mem false) := by
  have hE := hold_static P (r := false) (i := 3) (by decide) dat3_eq (.inl rfl)
  have hD := hold_static P (r := false) (i := 13) (by decide) dat13_eq (.inl rfl)
  unfold StdIdle spawnHooksCell
  rw [P.spawnHooks]
  refine ⟨⟨mapped_of hE 4 (by decide), (wordOf_base hE 4 (by decide)).trans (by decide +kernel)⟩,
    ⟨mapped_of hD 8 (by decide), (wordOf_base hD 8 (by decide)).trans (by decide +kernel)⟩,
    tlsWord 0xA0 8 0 (by decide) (by decide +kernel), 1, le_refl _, ?_⟩
  rw [show tb0 + BitVec.ofNat 64 0xA0 + 8#64 = tb0 + BitVec.ofNat 64 0xA8 by decide]
  exact tlsWord 0xA8 1 1 (by decide) (by decide +kernel)

/-- The dispatcher's `WORKER_ID` is at the linked address. -/
theorem workerCell_eq (P : LabelPlan) : hostWorkerCell tb0 = cell0 := congrArg (tb0 + ·) P.workerId

/-- `SCRATCH` is at the linked offset. -/
theorem scratchOff_eq (P : LabelPlan) : hostScratchOff = 0 := (congrArg BitVec.toNat P.scratch).trans (by decide)

theorem staticsOk_fresh (P : LabelPlan) : StaticsOk (σJ false) tb0 cell0 0 (MJ false) (mem false) := by
  unfold StaticsOk
  exact ⟨.inl (fresh_of P (.inl rfl)),
    .inl ⟨poolUninit P, fresh_of P (.inl rfl), tlsWord 0x40 8 0 (by decide) (by decide +kernel),
      by unfold NoWrap; decide, stdIdle P, spawnMapped P, spawnNoWrap P, lineJ, tlsScratch,
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
    gPowTables P, fun _ h ↦ (noBlocks P h).elim, .inl (fresh_of P (.inl rfl)), noPanic P, inTaskWord P, keysMapped P,
    keysNoWrap P, fun _ h ↦ Or.inl h⟩

/-! ### Ready -/

/-- `POOL` holds `poolJ`. -/
theorem pool_word (P : LabelPlan) : ProverAsm.Runtime.WordAt (mem true) (addrOf poolLabel) 8 poolJ.toNat :=
  ⟨mapped_of (hold_poolR P) 8 (by decide +kernel), (wordOf_base (hold_poolR P) 8 (by decide +kernel)).trans
    (by decide +kernel)⟩

/-- `POOL`'s `Once` word is `0`, initialized. -/
theorem pool_once (P : LabelPlan) : ProverAsm.Runtime.WordAt (mem true) (addrOf poolLabel + 8#64) 4 0 :=
  ⟨mapped_at (hold_poolR P) 8 4 (by decide +kernel), (wordOf_at (hold_poolR P) 8 4 (by decide +kernel)).trans
    (by decide +kernel)⟩

/-- `TOPOLOGY`'s counts: one performance worker, no efficiency worker. -/
theorem topo_perf (P : LabelPlan) : ProverAsm.Runtime.WordAt (mem true) (addrOf topologyLabel) 8 1 :=
  ⟨mapped_of (hold_topoR P) 8 (by decide +kernel), (wordOf_base (hold_topoR P) 8 (by decide +kernel)).trans
    (by decide +kernel)⟩

theorem topo_eff (P : LabelPlan) : ProverAsm.Runtime.WordAt (mem true) (addrOf topologyLabel + 8#64) 8 0 :=
  ⟨mapped_at (hold_topoR P) 8 8 (by decide +kernel), (wordOf_at (hold_topoR P) 8 8 (by decide +kernel)).trans
    (by decide +kernel)⟩

theorem topologyAt (P : LabelPlan) : TopologyAt 1 (mem true) :=
  ⟨1, 0, topo_perf P, topo_eff P, ⟨mapped_at (hold_topoR P) 16 4 (by decide +kernel),
    (wordOf_at (hold_topoR P) 16 4 (by decide +kernel)).trans (by decide +kernel)⟩, rfl, le_refl _⟩

/-- A word of the `Pool`. -/
theorem poolWord {r : Bool} (j n v : Nat) (hj : j + n ≤ 640)
    (hv : ((List.range n).map fun i ↦ (poolBlock.getD (j + i) 0).toNat * 256 ^ i).sum = v) :
    ProverAsm.Runtime.WordAt (mem r) (poolJ + BitVec.ofNat 64 j) n v := by
  have hl : j + n ≤ poolBlock.length := le_trans hj (by decide +kernel)
  exact ⟨mapped_at hold_pool j n hl, (wordOf_at hold_pool j n hl).trans hv⟩

theorem poolAt (P : LabelPlan) : PoolAt poolJ wpJ 1 (mem true) := by
  have hp : Mapped (mem true) poolJ poolBytes := mapped_of hold_pool _ (by decide +kernel)
  have hw : Mapped (mem true) wpJ (workerBytes * 1) := mapped_of hold_wp _ (by decide +kernel)
  unfold PoolAt
  refine ⟨pool_word P, pool_once P, hp, by unfold NoWrap; decide,
    poolWord 536 5 0 (by decide) (by decide +kernel), poolWord 544 5 0 (by decide) (by decide +kernel),
    poolWord 552 8 0 (by decide) (by decide +kernel), poolWord 576 8 _ (by decide) (by decide +kernel),
    poolWord 584 8 1 (by decide) (by decide +kernel), hw, by unfold NoWrap; decide, fun q hq ↦ ?_, noPanic P⟩
  rcases poolMem_cases hq with h | h
  · exact mapped_inRange hp h
  · exact mapped_inRange hw h

theorem poolPre (P : LabelPlan) :
    PoolPre poolJ wpJ 1 (scJ.tbs 0 + addrOf inTaskDtpoffLabel) cell0 (σJ true) (mem true) := by
  have hq : ∀ q, PoolMem poolJ wpJ 1 (mem true) q → 0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000338 := fun q h ↦
    live_win (poolMem_live h)
  have ht : (addrOf topologyLabel).toNat = 0x8000 := static_win P (i := 1) (by decide) dat1_eq
  have hp : (addrOf poolLabel).toNat = 0x8800 := static_win P (i := 5) (by decide) (congrArg Prod.fst dat5_eq)
  have hc : (addrOf globalPanicCountLabel).toNat = 0x9800 :=
    static_win P (i := 2) (by decide) (congrArg Prod.fst dat2_eq)
  refine ⟨poolAt P, by unfold Apart; decide, fun q h ↦ ?_, fun h ↦ ?_, fun i hi h ↦ ?_,
    fun q h ↦ live_not_own (poolMem_live h), fun l hl i hi h ↦ ?_, fun i hi h0 ↦ ?_⟩
  · have h1 := hq q h
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · unfold DispatchStatics at hs
      rcases hs with hs | hs | hs
      · have h2 := inRange_win (lo := 0x8000) (hi := 0x8018) (by rw [ht]; decide) (by decide) hs
        omega
      · have h2 := inRange_win (lo := 0x8800) (hi := 0x8810) (by rw [hp]; decide) (by decide) hs
        omega
      · have h2 := inRange_win (lo := 0x30000000) (hi := 0x30000100) (by decide) (by decide) hs
        omega
    · have h2 := inRange_win (lo := 0x9800) (hi := 0x9808) (by rw [hc]; decide) (by decide) hs
      omega
  · have h1 := hq _ h
    have e : (scJ.tbs 0 + addrOf inTaskDtpoffLabel).toNat = 0x30000060 := by
      rw [P.inTask]
      decide
    rw [e] at h1
    omega
  · have h1 := hq _ h
    have e0 : cell0.toNat = 0x30000040 := by decide
    have e := toNat_byte (a := cell0) (i := i) (hi := 0x30000100) (by rw [e0]; omega) (by decide)
    rw [e, e0] at h1
    omega
  · have h1 := hq _ h
    have h2 := runtimeSyms_idxOf_lt l hl
    have e0 := toNat_gotAddr P.got (by decide) hl
    have e := toNat_byte (a := gotAddr l) (i := i) (hi := 0xB000) (by omega) (by decide)
    rw [e, e0] at h1
    omega
  · obtain rfl : i = 0 := by omega
    exact absurd h0 once_ne

/-- The ready path: the pool between two dispatches, of one worker. -/
theorem poolReadyCore (P : LabelPlan) :
    ProverAsm.Statement.Commit.X64.PoolReadyCore (σJ true) 1 poolJ wpJ cell0 scJ (mem true) :=
  ⟨topologyAt P, poolPre P, ⟨0, tlsWord 0x40 8 0 (by decide) (by decide +kernel), Nat.one_pos⟩, tlsScratch,
    (congrArg (tb0 + ·) P.workerId).symm, by unfold NoWrap; decide, List.mem_cons_self,
    List.mem_cons_of_mem _ (List.mem_singleton_self _), fun i hi h0 ↦ by
      obtain rfl : i = 0 := by omega
      exact absurd h0 once_ne⟩

/-- The pool ready for a call that dispatches: the dispatcher's `SCRATCH` cell is apart from the GOT slots too. -/
theorem poolReady (P : LabelPlan) :
    ProverAsm.Statement.Commit.X64.PoolReady (σJ true) 1 poolJ wpJ cell0 scJ (mem true) :=
  ⟨poolReadyCore P, fun _ _ ↦ gotApart_win (a := scratchCell tb0 0) P (by decide) (.inr (by decide))⟩

theorem staticsOk_ready (P : LabelPlan) : StaticsOk (σJ true) tb0 cell0 0 (MJ true) (mem true) := by
  have hro : RodataSafe (σJ true) poolJ wpJ 1 (mem true) imageRegions := fun a ha ↦ by
    obtain ⟨h1, -, hm⟩ := img_reg P (r := true) ha
    refine ⟨hm, fun i hi ↦ ?_⟩
    have e := toNat_byte (a := a.1) (i := i) (hi := 0x2200090) (by omega) (by decide)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := own_win h
      rw [e] at this
      omega
    · have := live_win (poolMem_live h)
      rw [e] at this
      omega
  have hsc : ∀ p, InRegions (scJ.regions 1) p → InRange (scratchCell tb0 0) scratchCellBytes p := by
    rintro p ⟨a, ha, hp⟩
    rw [show scJ.regions 1 = [(scratchCell tb0 0, scratchCellBytes), lineBlock lineJ] from rfl] at ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hp
    · obtain rfl := List.mem_singleton.1 ha
      exact absurd hp (Nat.not_lt_zero _)
  unfold StaticsOk
  exact ⟨.inr ⟨1, topologyAt P⟩,
    .inr ⟨1, poolJ, wpJ, scJ, rfl, rfl, poolReadyCore P, hro, fun p h ↦ h.elim (fun h ↦ Or.inr ⟨rfl, h⟩)
      fun h ↦ Or.inl (Or.inl (hsc p h))⟩,
    gPowTables P, fun _ h ↦ (noBlocks P h).elim, .inl (fresh_of P (.inr dlog_ne)), noPanic P, inTaskWord P,
    keysMapped P, keysNoWrap P, fun _ h ↦ Or.inl h⟩

theorem staticsOk (P : LabelPlan) (r : Bool) : StaticsOk (σJ r) tb0 cell0 0 (MJ r) (mem r) := by
  cases r with
  | false => exact staticsOk_fresh P
  | true => exact staticsOk_ready P

/-- **`MJ r` is the least statics' memory** at the state of the path `r`: every `M` that `StaticsOk` admits there holds
it. On the fresh path `StaticsOk` always asks for the thread-local cells. On the ready path it also asks for the memory
of the pool it names, and `POOL`, `TOPOLOGY` and the `Pool` name `poolJ`, `wpJ` and one worker. -/
theorem staticsOk_least (P : LabelPlan) {r : Bool} {M : BitVec 64 → Prop}
    (h : StaticsOk (σJ r) tb0 cell0 0 M (mem r)) : ∀ p, MJ r p → M p := by
  obtain ⟨-, hpool, -, -, -, -, -, -, -, htls⟩ := h
  rintro p (hp | ⟨rfl, hp⟩)
  · exact htls p hp
  rcases hpool with ⟨⟨s, hs, hs0⟩, -⟩ | ⟨T, pool, wp, sc, -, -, ⟨⟨perf, eff, h1, h2, -, hT, -⟩, hpp, -⟩, -, hM⟩
  · exact absurd (hs.2.symm.trans (pool_once P).2) hs0
  · obtain ⟨hp1, -, -, -, -, -, -, hw1, -⟩ := hpp.pool
    obtain rfl : pool = poolJ := BitVec.eq_of_toNat_eq (hp1.2.symm.trans (pool_word P).2)
    have hwp : ProverAsm.Runtime.WordAt (mem true) (poolJ + BitVec.ofNat 64 576) 8 wpJ.toNat :=
      poolWord 576 8 _ (by decide) (by decide +kernel)
    obtain rfl : wp = wpJ := BitVec.eq_of_toNat_eq (hw1.2.symm.trans hwp.2)
    have e1 : perf = 1 := h1.2.symm.trans (topo_perf P).2
    have e2 : eff = 0 := h2.2.symm.trans (topo_eff P).2
    obtain rfl : T = 1 := by omega
    exact hM p (.inl hp)

/-! ## The premise -/

/-- **The entries' image premise holds** on the path `r`, for a call with `n ≤ 2 ^ 30` bytes of stack and a buffer of
one unit, of one byte (`prove`) or eight (`execute`), with the least statics' memory and the live heap's bytes the live
blocks'. -/
theorem entryImg (P : LabelPlan) (r : Bool) {n unit : Nat} (hn : n ≤ 2 ^ 30) (hu : unit = 1 ∨ unit = 8) :
    ProverAsm.Statement.X64.EntryImg tb0 cell0 0 (MJ r) (LvJ r) n unit RJ bufJ 1 (σJ r) (mJ r) := by
  unfold ProverAsm.Statement.X64.EntryImg ImageApart StaticsMemSafe
  refine ⟨⟨imageSafe P, fun p hp hc ↦ ?_⟩, staticsOk P r, fun p hc hM ↦ ?_, fun p hM ↦ ⟨fun h ↦ ?_, ?_, fun hi ↦ ?_⟩,
    fun b hb p hp ↦ ⟨b, hb, hp⟩, fun p hs hL ↦ ?_, fun p hT hL ↦ ?_⟩
  · have h1 := img_win P hp
    have h2 := callObj_win hn hu hc
    omega
  · have h1 := mj_win P hM
    have h2 := callObj_win hn hu hc
    omega
  · rcases hM with hM | ⟨rfl, hM⟩
    · have h1 := tlsCells_win P hM
      have h2 := own_win h
      omega
    · exact live_not_own (poolMem_live hM) h
  · have h1 := mj_win P hM
    exact gotApart_win P (by omega) (.inr (by omega))
  · have h1 := mj_win P hM
    have h2 := img_win P hi
    omega
  · have h1 := stk_win hn hs
    have h2 := live_win hL
    omega
  · have h1 := tlsCells_win P hT
    have h2 := live_win hL
    omega

/-- **`EntryImg` with the pool not initialized** (`PoolUninit`). -/
theorem entryImg_fresh (P : LabelPlan) {n unit : Nat} (hn : n ≤ 2 ^ 30) (hu : unit = 1 ∨ unit = 8) :
    PoolUninit (mJ false).dmem ∧
      ProverAsm.Statement.X64.EntryImg tb0 cell0 0 (MJ false) (LvJ false) n unit RJ bufJ 1 (σJ false) (mJ false) :=
  ⟨poolUninit P, entryImg P false hn hu⟩

/-- **`EntryImg` with the pool ready** (`PoolReady`, one worker). -/
theorem entryImg_ready (P : LabelPlan) {n unit : Nat} (hn : n ≤ 2 ^ 30) (hu : unit = 1 ∨ unit = 8) :
    ProverAsm.Statement.Commit.X64.PoolReady (σJ true) 1 poolJ wpJ cell0 scJ (mJ true).dmem ∧
      ProverAsm.Statement.X64.EntryImg tb0 cell0 0 (MJ true) (LvJ true) n unit RJ bufJ 1 (σJ true) (mJ true) :=
  ⟨poolReady P, entryImg P true hn hu⟩

end

#guard_axioms entryImg_fresh
#guard_axioms entryImg_ready
#guard_axioms staticsOk_least

end ProverAsm.Witness.EntryImg

end
