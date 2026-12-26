module

public import ProverAsm.Witness.EntryImg.Secs
public import ProverAsm.Witness.Commit
public import Elf.X64.Sym.Run

/-!
# The joint witness: the addresses

Where the witness's memory puts each region, as numbers, so that nothing here depends on the labels:

- the statics (`proverData`) from `0x8000` (`datAddr`; `TOPOLOGY`, `POOL` and `GLOBAL_PANIC_COUNT` where the witness's
  C library has them, `LibcWitness.topoW`, `poolW`, `panicW`), the runtime's GOT slots at `0xA000` (`LibcWitness.gotW`);
- the read-only tables (`roSecs`) from `0x1000000`, `0x4000` bytes apart, the relocated tables (`proverRelro`) from
  `0x2000000`, `0x800` bytes apart, the `tls_index`es from `0x2200000`;
- the output's struct, the input's struct, its one instruction record and the output's buffer from `0x5000000`;
- the heap `[0x10000000, 0x20000000)` (`LibcWitness.bumpAddr`), the pool's two blocks in it;
- the thread-locals as an executable's `.tdata` and `.tbss` start them (160 bytes, the pinned prover's), twice: from
  `0x30000000` (`LibcWitness.tlsBase`, the address `__tls_get_addr` returns) and in the 160 bytes below it;
- the stack `[0x40000000, 0x80000010)`, RSP at `0x80000008`.

`lays_chain`: these regions are in order and apart. `LabelPlan`: what the proofs ask of the labels, met by the
witness's host (`Host.lean`).
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Witness.Commit

/-! ## Regions in order -/

/-- The regions of `l`, addresses and sizes, are in order from `lo`, apart, and end by `2 ^ 62`. -/
def chain : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | lo, r :: l => decide (lo ≤ r.1) && (decide (r.1 + r.2 ≤ 2 ^ 62) && chain (r.1 + r.2) l)

theorem chain_spec : ∀ (l : List (Nat × Nat)) (lo : Nat), chain lo l = true →
    (∀ r ∈ l, lo ≤ r.1 ∧ r.1 + r.2 ≤ 2 ^ 62) ∧ l.Pairwise fun r r' ↦ r.1 + r.2 ≤ r'.1
  | [], _, _ => ⟨fun _ h ↦ absurd h List.not_mem_nil, .nil⟩
  | r :: l, lo, h => by
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨i1, i2⟩ := chain_spec l (r.1 + r.2) h3
    refine ⟨fun s hs ↦ ?_, List.pairwise_cons.2 ⟨fun s hs ↦ (i1 s hs).1, i2⟩⟩
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨h1, h2⟩
    · obtain ⟨j1, j2⟩ := i1 s hs
      exact ⟨by omega, j2⟩

/-- The address `n` is the number `n`. -/
theorem toNat_lit {n : Nat} (h : n ≤ 2 ^ 62) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt h (by decide))

theorem layOk_of_chain {l : List (Nat × Nat)} (h : chain 0 l = true) :
    LayOk (l.map fun r ↦ (BitVec.ofNat 64 r.1, r.2)) := by
  obtain ⟨h1, h2⟩ := chain_spec l 0 h
  have e : ∀ r ∈ l, (BitVec.ofNat 64 r.1).toNat = r.1 := fun r hr ↦
    toNat_lit (le_trans (Nat.le_add_right _ _) (h1 r hr).2)
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    show (BitVec.ofNat 64 s.1).toNat + s.2 ≤ 2 ^ 64
    rw [e s hs]
    exact le_trans (h1 s hs).2 (by decide)
  · rw [List.pairwise_map]
    refine h2.imp_of_mem fun {a b} ha hb hab ↦ .inl ?_
    show (BitVec.ofNat 64 a.1).toNat + a.2 ≤ (BitVec.ofNat 64 b.1).toNat
    rw [e a ha, e b hb]
    exact hab

/-! ## Bytes in regions -/

/-- The bytes `[a, a + n)` of a literal `a` are an interval. -/
theorem inRange_lit_iff {a n : Nat} {p : BitVec 64} (h : a + n ≤ 2 ^ 62) :
    InRange (BitVec.ofNat 64 a) n p ↔ a ≤ p.toNat ∧ p.toNat < a + n := by
  have e := toNat_lit (n := a) (by omega)
  rw [Sym.inRange_iff (by rw [e]; exact le_trans h (by decide)), e]

/-- A byte of a region that does not wrap is between its ends. -/
theorem inRange_win {a p : BitVec 64} {n lo hi : Nat} (h : lo ≤ a.toNat ∧ a.toNat + n ≤ hi) (hhi : hi ≤ 2 ^ 62)
    (hp : InRange a n p) : lo ≤ p.toNat ∧ p.toNat < hi := by
  rw [Sym.inRange_iff (le_trans h.2 (le_trans hhi (by decide)))] at hp
  omega

/-- Byte `i` of a region that does not wrap. -/
theorem toNat_byte {a : BitVec 64} {i hi : Nat} (h : a.toNat + i ≤ hi) (hhi : hi ≤ 2 ^ 62) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i :=
  Sym.toNat_add_ofNat _ _ (lt_of_le_of_lt (le_trans h hhi) (by decide))

/-! ## The addresses -/

/-- Read-only table `j`'s address. -/
def roAddr (j : Nat) : Nat := 0x1000000 + 0x4000 * j

/-- Relocated table `j`'s address. -/
def relAddr (j : Nat) : Nat := 0x2000000 + 0x800 * j

/-- `tls_index` `j`'s address. -/
def tlsAddr (j : Nat) : Nat := 0x2200000 + 16 * j

/-- Static `i`'s address: `TOPOLOGY` (`1`) at `0x8000`, `POOL` (`5`) at `0x8800`, `GLOBAL_PANIC_COUNT` (`2`) at
`0x9800`, the others from `0xB000`. -/
def datAddr (i : Nat) : Nat :=
  [0xB000, 0x8000, 0x9800, 0xD800, 0xB400, 0x8800, 0xB800, 0xBC00, 0xDE00, 0xC000, 0xDA00, 0xC400, 0xC800, 0xCC00,
    0xD000, 0xD400, 0xDC00].getD i 0

/-- Static `i`. -/
def dat (i : Nat) : Label × List RelroItem := proverData.getD i default

/-- Static `i`'s bytes' count. -/
def datSize (i : Nat) : Nat := ((dat i).2.map RelroItem.size).sum

theorem data_length : proverData.length = 17 := by decide +kernel

/-- Each static is one of the 17. -/
theorem mem_dat {t : Label × List RelroItem} (ht : t ∈ proverData) : ∃ i < 17, t = dat i := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  exact ⟨i, data_length ▸ hi, by simp [dat, List.getD_eq_getElem?_getD, hi]⟩

theorem dat1_eq : (dat 1).1 = topologyLabel := by decide +kernel

theorem dat5_eq : dat 5 = (poolLabel, [.bytes [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0]]) := by decide +kernel

theorem dat2_eq : dat 2 = (globalPanicCountLabel, [.bytes (List.replicate 8 0)]) := by decide +kernel

theorem dat7_eq : dat 7 = (Build.X64.gPowTablesLabel, [.bytes (List.replicate 48 0 ++ [3, 0, 0, 0, 0, 0, 0, 0])]) := by
  decide +kernel

theorem dat3_eq : dat 3 = (envLockLabel, [.bytes (List.replicate 12 0)]) := by decide +kernel

theorem dat14_eq : dat 14 = (minStackDlsymLabel, [.bytes [1, 0, 0, 0, 0, 0, 0, 0]]) := by decide +kernel

theorem dat11_eq : dat 11 = (hrkAvail, [.bytes [1]]) := by decide +kernel

theorem dat12_eq : dat 12 = (hrkInsecure, [.bytes [1]]) := by decide +kernel

theorem dat13_eq : dat 13 = (hrkDevice, [.bytes [3, 0, 0, 0, 0, 0, 0, 0]]) := by decide +kernel

/-- The statics are in `[0x8000, 0xE000)`, off the GOT slots `[0xA000, 0xA068)`. -/
theorem dat_bounds : ∀ i < 17, 0x8000 ≤ datAddr i ∧ datAddr i + datSize i ≤ 0xE000 ∧
    (datAddr i + datSize i ≤ 0xA000 ∨ 0xA068 ≤ datAddr i) := by decide +kernel

theorem relro_length : proverRelro.length = 156 := by decide +kernel

theorem relro_size : ∀ t ∈ proverRelro, (t.2.map RelroItem.size).sum ≤ 0x800 := by decide +kernel

theorem tls_length : tlsIndexSyms.length = 9 := by decide +kernel

/-! ## The layout -/

/-- The statics' regions and the GOT slots', in order. -/
def lowLay : List (Nat × Nat) :=
  [(datAddr 1, datSize 1), (datAddr 5, datSize 5), (datAddr 2, datSize 2), (0xA000, 104), (datAddr 0, datSize 0),
    (datAddr 4, datSize 4), (datAddr 6, datSize 6), (datAddr 7, datSize 7), (datAddr 9, datSize 9),
    (datAddr 11, datSize 11), (datAddr 12, datSize 12), (datAddr 13, datSize 13), (datAddr 14, datSize 14),
    (datAddr 15, datSize 15), (datAddr 3, datSize 3), (datAddr 10, datSize 10),
    (datAddr 16, datSize 16), (datAddr 8, datSize 8)]

/-- The read-only tables' regions. -/
def roLay : List (Nat × Nat) := roSecs.zipIdx.map fun x ↦ (roAddr x.2, x.1.2.length)

/-- The relocated tables' regions. -/
def relLay : List (Nat × Nat) := proverRelro.zipIdx.map fun x ↦ (relAddr x.2, (x.1.2.map RelroItem.size).sum)

/-- The `tls_index`es, the output's struct, the input's struct, its instruction record, the output's buffer, the
heap's bump word, the `Pool`'s header and block, the workers' array's, the started worker's thread's and its scratch
line's, the dispatcher's two thread-local blocks, the started worker's stack and its two thread-local blocks above
it, the dispatcher's stack. -/
def hiLay : List (Nat × Nat) :=
  [(0x2200000, 144), (0x5000000, 32), (0x5100000, 192), (0x5100100, 96), (0x5200000, 8), (0x10000000, 8),
    (0x10000078, 8), (0x10000080, 640), (0x10000318, 8), (0x10000320, 48), (0x10000358, 8), (0x10000360, 48),
    (0x100003B8, 8), (0x100003C0, 128), (0x2FFFFF60, 160), (0x30000000, 160), (0x30100000, 0xFFF60),
    (0x301FFF60, 160), (0x30200000, 160), (0x40000000, 0x40000010)]

/-- The memory's regions. -/
def lays : List (Nat × Nat) := lowLay ++ (roLay ++ (relLay ++ hiLay))

/-- **The regions are in order and apart.** -/
theorem lays_chain : chain 0 lays = true := by decide +kernel

/-! ## The call's and the pool's addresses -/

/-- The dispatcher's block of thread-local storage, as `__tls_get_addr` returns it. -/
abbrev tb0 : BitVec 64 := BitVec.ofNat 64 0x30000000

/-- The started worker's, as `__tls_get_addr` returns it to that thread. -/
abbrev tb1 : BitVec 64 := BitVec.ofNat 64 0x30200000

/-- Where the program's thread-locals start against `tb0`, in the two modes of a link:
- `false`, the call of `__tls_get_addr` kept: at `tb0`, each `@DTPOFF` its place in the program's block;
- `true`, the call relaxed to a read of the thread pointer, as a linker does for an executable: `tb0` is the thread
  pointer, the block of 160 bytes ends there, and each `@DTPOFF` is negative, here modulo `2 ^ 64`. -/
def modOff (neg : Bool) : Nat := if neg then 2 ^ 64 - 0xA0 else 0

/-- Where the program's thread-locals start in the dispatcher's block: `SCRATCH` is the first. -/
def hostTls [Kraken.Labels] : BitVec 64 := tb0 + addrOf scratchDtpoffLabel

/-- Where they start in the started worker's block. -/
def hostTls1 [Kraken.Labels] : BitVec 64 := tb1 + addrOf scratchDtpoffLabel

/-- The output's struct (RSI), the input's struct (RDI), its instruction record, the output's buffer, RSP. -/
abbrev outJ : BitVec 64 := BitVec.ofNat 64 0x5000000
abbrev inpJ : BitVec 64 := BitVec.ofNat 64 0x5100000
abbrev insJ : BitVec 64 := BitVec.ofNat 64 0x5100100
abbrev bufJ : BitVec 64 := BitVec.ofNat 64 0x5200000
abbrev rspJ : BitVec 64 := BitVec.ofNat 64 0x80000008

/-- The pool's blocks on the ready paths: the `Pool` and its workers' array. -/
abbrev poolJ : BitVec 64 := BitVec.ofNat 64 0x10000080
abbrev wpJ : BitVec 64 := BitVec.ofNat 64 0x10000320

/-- The started worker's: its thread's block, its scratch's line buffer, and the lowest address of its stack. -/
abbrev thJ : BitVec 64 := BitVec.ofNat 64 0x10000360
abbrev lnJ : BitVec 64 := BitVec.ofNat 64 0x100003C0
abbrev stk1 : BitVec 64 := BitVec.ofNat 64 0x30100000

/-- **The paths**: no pool yet, a pool of one worker, a pool of two workers, of which one is a started thread. -/
inductive Path where
  | fresh
  | one
  | two
  deriving DecidableEq

/-- The pool's workers on a path (`num_threads()`), `0` before the pool is set up. -/
def workers : Path → Nat
  | .fresh => 0
  | .one => 1
  | .two => 2

/-! ## The labels -/

/-- **What the proofs ask of the labels**: each table, static and `tls_index` at its address above, `SCRATCH`'s
`@DTPOFF` that of one of the two modes (`modOff`), the four others at the thread-locals' places after `SCRATCH`, and the
runtime's GOT slots at `0xA000`. -/
structure LabelPlan [Kraken.Labels] : Prop where
  ro : ∀ j (hj : j < roSecs.length), addrOf roSecs[j].1 = BitVec.ofNat 64 (roAddr j)
  rel : ∀ j (hj : j < proverRelro.length), addrOf proverRelro[j].1 = BitVec.ofNat 64 (relAddr j)
  tls : ∀ j (hj : j < tlsIndexSyms.length), addrOf tlsIndexSyms[j] = BitVec.ofNat 64 (tlsAddr j)
  dat : ∀ i < 17, addrOf (dat i).1 = BitVec.ofNat 64 (datAddr i)
  scratch : ∃ neg, addrOf scratchDtpoffLabel = BitVec.ofNat 64 (modOff neg)
  spawnHooks : (Kraken.label! spawnHooksDtpoffLabel).toBitVec = addrOf scratchDtpoffLabel + BitVec.ofNat 64 0x28
  inTask : addrOf inTaskDtpoffLabel = addrOf scratchDtpoffLabel + BitVec.ofNat 64 0x58
  workerId : addrOf workerIdDtpoffLabel = addrOf scratchDtpoffLabel + BitVec.ofNat 64 0x60
  keys : (Kraken.label! keysDtpoffLabel).toBitVec = addrOf scratchDtpoffLabel + BitVec.ofNat 64 0x78
  got : ∀ l ∈ runtimeSyms, gotAddr l = BitVec.ofNat 64 (0xA000 + 8 * runtimeSyms.idxOf l)

end ProverAsm.Witness.EntryImg

end
