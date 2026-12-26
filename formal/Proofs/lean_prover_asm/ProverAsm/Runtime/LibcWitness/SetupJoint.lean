module

public import ProverAsm.Runtime.LibcWitness.States
public import ProverAsm.Runtime.LibcWitness.HostImage
public import ProverAsm.Runtime.LibcWitness.EnvVar
public import ProverAsm.Runtime.LibcWitness.OnceCall
public import ProverAsm.Runtime.StdStatics
public import Bridge.ProverAsm.Statement.Runtime

/-!
# The setups' contracts can be used together with the other contracts, on one host

A contract with a precondition that no state meets, or whose names mean different things than another contract's, is
worthless. So here is one host (`host`), one runtime (`wrt B`) and one entry state for each setup:

- `topology_applies`: `TOPOLOGY`'s contract applies at `mJ false`, where nothing is set up yet, and at `mJ true`, where
  `TOPOLOGY` is complete;
- `pool_applies`: the pool's contract applies at `mJ true`, for two threads;
- `others_hold`: on that host and for that runtime the contracts of the C library's functions, of `Once::call` and of
  `env::var` hold, with the dispatcher's block of thread-local storage at the same `tb` as in the setups' contracts.

`topology_applies` and `pool_applies` take the contract as a hypothesis, so they check its precondition word by word.
That the two contracts hold on this host, for its own small setups, is in `Setup.lean` and `SetupRun.lean`. The pinned setups' code is not
in it.
-/

@[expose] public section

namespace ProverAsm.Runtime.LibcWitness.SetupJoint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

/-- The words of the statics, each of 8 bytes at its address: `TOPOLOGY`, complete with two workers or not initialized;
`POOL`'s `Once` word `3`; `COUNTER` `1`; `DLSYM` `1`; `DEVICE` `3`; `getrandom`'s two flags; the bump word, `0x10000070`, and
the size of the one block below it, 80 bytes that nobody holds; the state byte of the dispatcher's `SPAWN_HOOKS`. -/
def words (b : Bool) : List (Nat × Nat) := [(0x8000, if b then 2 else 0), (0x8010, if b then 0 else 3), (0x8808, 3),
  (0x9200, 1), (0x9308, 1), (0x9330, 3), (0x9338, 0x0101), (0x10000000, 0x10000070), (0x10000018, 80),
  (0x300000D0, 1)]

/-- The byte at `i`: the image, the GOT slots of `runtimeSyms` and of `threadSyms`, `words`, else `0`. -/
def byt (b : Bool) (i : Nat) : UInt8 :=
  if 0x20000 ≤ i ∧ i < 0x21000 then imgByte i
  else if 0xA000 ≤ i ∧ i < 0xA068 then gotByte (i - 0xA000)
  else if 0xA068 ≤ i ∧ i < 0xA098 then
    UInt8.ofNat (imgAt (threadSyms.getD ((i - 0xA068) / 8) "") / 256 ^ ((i - 0xA068) % 8))
  else match (words b).find? fun w ↦ w.1 ≤ i && i < w.1 + 8 with
    | some (o, v) => UInt8.ofNat (v / 256 ^ (i - o))
    | none => 0

/-- All bytes from `0` to `0x40001000`. -/
def mem (b : Bool) : DataMem := writeBytes ∅ 0#64 (byt b) 0x40001000

/-- The entry: RSP at `0x40000008`; the return address is `0`. -/
def mJ (b : Bool) : MachineData where
  regs := { rsp := 0x40000008 }
  dmem := mem b

/-- RSP does not depend on the memory. -/
theorem rsp_mJ (b : Bool) : rspOf (mJ b) = 0x40000008#64 := rfl

theorem mem_get (b : Bool) (p : BitVec 64) :
    (mem b).get? p = if p.toNat < 0x40001000 then some (byt b p.toNat) else none := by
  rw [mem, get?_writeBytes _ _ _ _ _ (by decide), BitVec.sub_zero, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.getElem?_empty]

theorem mem_some (b : Bool) {p : BitVec 64} (h : p.toNat < 0x40001000) : ((mem b).get? p).isSome := by
  rw [mem_get, ite_eq_left h]; rfl

theorem at_nat {A i : Nat} (h : A + i < 2 ^ 64) : (BitVec.ofNat 64 A + BitVec.ofNat 64 i).toNat = A + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem mapped (b : Bool) {A n : Nat} (h : A + n ≤ 0x40001000) : Mapped (mem b) (BitVec.ofNat 64 A) n := fun i hi ↦
  mem_some b (by rw [at_nat (by omega)]; omega)

/-! ## Contents, checked -/

/-- The bytes `bs` are at `A`, whatever `TOPOLOGY` is. -/
def okBytes (A : Nat) (bs : List UInt8) : Bool :=
  decide (A + bs.length ≤ 0x40001000) &&
    (List.range bs.length).all fun i ↦ byt false (A + i) == bs.getD i 0 && byt true (A + i) == bs.getD i 0

/-- The `n` bytes at `A` are the word `v`. -/
def okWord (A n v : Nat) : Bool :=
  decide (v < 256 ^ n) && decide (A + n ≤ 0x40001000) && (List.range n).all fun i ↦
    byt false (A + i) == UInt8.ofNat (v / 256 ^ i) && byt true (A + i) == UInt8.ofNat (v / 256 ^ i)

theorem word (b : Bool) {A n v : Nat} (h : okWord A n v = true) : WordAt (mem b) (BitVec.ofNat 64 A) n v := by
  simp only [okWord, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine wordAt_of_digits h1 fun i hi ↦ ?_
  rw [mem_get, at_nat (by omega), ite_eq_left (by omega)]
  cases b
  · rw [(h3 i hi).1]
  · rw [(h3 i hi).2]

/-- `okWord` at one of the two states, for the words of `TOPOLOGY`. -/
def okWordB (b : Bool) (A n v : Nat) : Bool :=
  decide (v < 256 ^ n) && decide (A + n ≤ 0x40001000) && (List.range n).all fun i ↦ byt b (A + i) == UInt8.ofNat (v / 256 ^ i)

theorem wordB (b : Bool) {A n v : Nat} (h : okWordB b A n v = true) : WordAt (mem b) (BitVec.ofNat 64 A) n v := by
  simp only [okWordB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine wordAt_of_digits h1 fun i hi ↦ ?_
  rw [mem_get, at_nat (by omega), ite_eq_left (by omega), h3 i hi]

theorem bytes (b : Bool) {A : Nat} {bs : List UInt8} (h : okBytes A bs = true) :
    BytesAt (mem b) (BitVec.ofNat 64 A) bs := by
  simp only [okBytes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨h2, h3⟩ := h
  intro i hi
  have e : bs.getD i 0 = bs[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [mem_get, at_nat (by omega), ite_eq_left (by omega)]
  cases b
  · rw [(h3 i hi).1, e]
  · rw [(h3 i hi).2, e]

/-- `l` is one of the image's labels. -/
def isImg (l : Label) : Bool := imgMap.contains (l, imgAt l) && decide (imgAt l < 0x21000)

theorem img {l : Label} (h : isImg l = true) :
    (Kraken.label! l).toBitVec = BitVec.ofNat 64 (imgAt l) ∧ (Kraken.label! l).toBitVec.toNat = imgAt l := by
  simp only [isImg, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  have e : (Kraken.label! l).toBitVec = BitVec.ofNat 64 (imgAt l) := host_img h.1
  refine ⟨e, ?_⟩
  rw [e, BitVec.toNat_ofNat]
  omega

/-- The word at `o` of the label `l`. -/
theorem wordL (b : Bool) {l : Label} {o n v : Nat} (h : (isImg l && okWord (imgAt l + o) n v) = true) :
    WordAt (mem b) ((Kraken.label! l).toBitVec + BitVec.ofNat 64 o) n v := by
  rw [Bool.and_eq_true] at h
  rw [(img h.1).1, ← BitVec.ofNat_add]
  exact word b h.2

theorem wordL0 (b : Bool) {l : Label} {n v : Nat} (h : (isImg l && okWord (imgAt l) n v) = true) :
    WordAt (mem b) (Kraken.label! l).toBitVec n v := by
  rw [Bool.and_eq_true] at h
  rw [(img h.1).1]
  exact word b h.2

/-- The word at `o` of the label `l` is the address of `f`. -/
theorem wordF (b : Bool) {l f : Label} {o : Nat} (h : (isImg f && (isImg l && okWord (imgAt l + o) 8 (imgAt f))) = true) :
    WordAt (mem b) ((Kraken.label! l).toBitVec + BitVec.ofNat 64 o) 8 (Kraken.label! f).toBitVec.toNat := by
  rw [Bool.and_eq_true] at h
  rw [(img h.1).2]
  exact wordL b h.2

theorem bytesL (b : Bool) {l : Label} {bs : List UInt8} (h : (isImg l && okBytes (imgAt l) bs) = true) :
    BytesAt (mem b) (Kraken.label! l).toBitVec bs := by
  rw [Bool.and_eq_true] at h
  rw [(img h.1).1]
  exact bytes b h.2

/-- The jump table's entry `i`, from the table's address `t` to the target's `x`. -/
def jumpWord (t x : Nat) : BitVec 32 := BitVec.ofNat 32 (x + 2 ^ 32 - t)

def okJump (t : Label) (n : Nat) (target : Nat → Label) : Bool :=
  isImg t && (List.range n).all fun i ↦ isImg (target i) &&
    (okWord (imgAt t + 4 * i) 4 (jumpWord (imgAt t) (imgAt (target i))).toNat &&
      BitVec.ofNat 64 (imgAt t) + (jumpWord (imgAt t) (imgAt (target i))).signExtend 64 ==
        BitVec.ofNat 64 (imgAt (target i)))

theorem jump (b : Bool) {t : Label} {n : Nat} {target : Nat → Label} (h : okJump t n target = true) :
    JumpTab (mem b) t n target := by
  simp only [okJump, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  intro i hi
  obtain ⟨h1, h2, h3⟩ := h.2 i hi
  refine ⟨jumpWord (imgAt t) (imgAt (target i)), ?_, ?_⟩
  · rw [(img h.1).1, ← BitVec.ofNat_add]
    exact word b h2
  · rw [(img h.1).1, (img h1).1]
    exact h3

/-! ## Regions -/

/-- **Where the image and its slots are**: `RtPre` and the setups' writes leave these bytes alone. -/
def InImg (q : BitVec 64) : Prop := (0xA068 ≤ q.toNat ∧ q.toNat < 0xA098) ∨ (0x20000 ≤ q.toNat ∧ q.toNat < 0x21000)

/-- A region of the image: data memory that does not wrap around, inside `InImg`. -/
def Reg (b : Bool) (a : BitVec 64) (n : Nat) : Prop := Mapped (mem b) a n ∧ NoWrap a n ∧ ∀ q, InRange a n q → InImg q

theorem in_nat {A n : Nat} {q : BitVec 64} (h : InRange (BitVec.ofNat 64 A) n q) (hA : A + n < 2 ^ 64) :
    A ≤ q.toNat ∧ q.toNat < A + n := by
  unfold InRange at h
  have h1 := q.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := A) (by omega)] at h
  omega

/-- The `n` bytes at `A` are in the image. -/
def okAt (A n : Nat) : Bool := decide ((0xA068 ≤ A ∧ A + n ≤ 0xA098) ∨ (0x20000 ≤ A ∧ A + n ≤ 0x21000))

theorem reg_nat (b : Bool) {A n : Nat} (h : okAt A n = true) : Reg b (BitVec.ofNat 64 A) n := by
  rw [okAt, decide_eq_true_eq] at h
  refine ⟨mapped b (by omega), ?_, fun q hq ↦ ?_⟩
  · unfold NoWrap; rw [BitVec.toNat_ofNat]; omega
  · have := in_nat hq (by omega)
    unfold InImg
    omega

theorem reg (b : Bool) {l : Label} {n : Nat} (h : (isImg l && okAt (imgAt l) n) = true) :
    Reg b (Kraken.label! l).toBitVec n := by
  rw [Bool.and_eq_true] at h
  rw [(img h.1).1]
  exact reg_nat b h.2

theorem reg_at (b : Bool) {l : Label} {o n : Nat} (h : (isImg l && okAt (imgAt l + o) n) = true) :
    Reg b ((Kraken.label! l).toBitVec + BitVec.ofNat 64 o) n := by
  rw [Bool.and_eq_true] at h
  rw [(img h.1).1, ← BitVec.ofNat_add]
  exact reg_nat b h.2

/-- A slot's address in the layout. -/
def slotAt (l : Label) : Nat := (lay.lookupGot l).getD 0

/-- The slot of `l` is in the image and holds `l`'s address. -/
def okSlot (l : Label) : Bool :=
  lay.lookupGot l == some (slotAt l) && (okAt (slotAt l) 8 && (isImg l && okWord (slotAt l) 8 (imgAt l)))

theorem slot (b : Bool) {l : Label} (h : okSlot l = true) : Reg b (gotAddr l) 8 ∧ SlotBound (mJ b) l := by
  simp only [okSlot, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold SlotBound
  rw [host_slot h1]
  refine ⟨reg_nat b h2, ?_⟩
  rw [(img h3).2]
  exact word b h4

/-! ## The runtime -/

theorem scrRet {b : Bool} {q : BitVec 64} (h : scratchRet (mJ b) 64 q) : 0x3FFFFFC8 ≤ q.toNat ∧ q.toNat < 0x40000010 := by
  unfold scratchRet at h
  rw [rsp_mJ] at h
  exact in_nat (A := 0x3FFFFFC8) (n := 72) h (by decide)

/-- **The runtime's state**: its 16 bytes, the heap from `0x10000070` and the header of the block below it; nothing is live. -/
def σJ : RtState := ⟨fun p ↦ InRange bumpW 16 p ∨ (0x10000070 ≤ p.toNat ∧ p.toNat < heapEnd) ∨ InHdr [heapStart + 8] p, [], wtls 0, wthr 0,
  fun _ ↦ 0⟩

theorem heapInv (b : Bool) : HeapInv σJ (mem b) 0x10000070 := by
  refine ⟨word b (A := 0x10000000) (by decide +kernel), by decide, by decide, by decide,
    fun i hi => .inl (inRange_ofNat hi (by decide)), fun p h1 h2 => ?_, (fun _ h => nomatch h),
    owns_zero (word b (A := 0x10000008) (by decide +kernel))
      (.cons (n := 80) (word b (A := 0x10000018) (by decide +kernel)) (by decide) .nil) fun _ => Iff.rfl,
    0, word b (A := 0x10000008) (by decide +kernel), rfl, rfl, fun h => absurd rfl h⟩
  have h2' : p.toNat < 0x20000000 := h2
  exact ⟨.inr (.inl ⟨h1, h2⟩), mem_some b (by omega)⟩

theorem not_own {q : BitVec 64} (h : q.toNat < 0x10000000 ∨ 0x20000000 ≤ q.toNat) : ¬ σJ.own q := fun ho ↦ by
  have := (heapInv false).own_heap ho
  omega

theorem rtPre (b : Bool) : RtPre (wrt 64) 64 σJ (mJ b) := by
  refine ⟨⟨by rw [rsp_mJ]; decide, by rw [rsp_mJ]; decide, by rw [rsp_mJ]; exact mapped b (A := 0x3FFFFFC8) (n := 72) (by decide)⟩, ⟨_, heapInv b⟩,
    ⟨(fun _ h => nomatch h), .nil, (fun _ h => nomatch h)⟩, fun p hp => not_own (.inr (by have := scrRet hp; omega)),
    ⟨fun l hl => ⟨wordAt_of_digits (BitVec.isLt _) fun i hi => ?_, ?_, fun i hi => not_own (.inl ?_)⟩,
      (fun _ h => nomatch h), gotPairwise_of (base := 0xA000) fun l hl => by
        simpa using gotAddr_toNat hl (i := 0) (by decide)⟩, fun l hl i hi hs => ?_⟩
  · obtain ⟨hj, hl'⟩ := runtimeSyms_idx l hl
    have e := gotAddr_toNat hl hi
    show (mem b).get? _ = _
    rw [mem_get, e, ite_eq_left (by omega), byt, ite_eq_right (by omega), ite_eq_left (by omega), gotByte,
      show 0xA000 + 8 * runtimeSyms.idxOf l + i - 0xA000 = 8 * runtimeSyms.idxOf l + i by omega,
      show (8 * runtimeSyms.idxOf l + i) / 8 = runtimeSyms.idxOf l by omega,
      show (8 * runtimeSyms.idxOf l + i) % 8 = i by omega, hl']
  · have := (runtimeSyms_idx l hl).1
    have e := gotAddr_toNat hl (i := 0) (by decide)
    rw [show gotAddr l + BitVec.ofNat 64 0 = gotAddr l from BitVec.add_zero _] at e
    unfold NoWrap
    omega
  · have := gotAddr_bounds hl hi
    omega
  · have := gotAddr_bounds hl hi
    have := scrRet hs
    omega

theorem gotApart {a : BitVec 64} {n : Nat} (h : ∀ q, InRange a n q → q.toNat < 0xA000 ∨ 0xA068 ≤ q.toNat) :
    GotApart a n := fun l hl i hi hr => by
  have := gotAddr_bounds hl hi
  have := h _ hr
  omega

/-! ## The statics -/

/-- Where the statics that the setups write or keep are: std's from `0x9200`, the dispatcher's thread-locals. -/
def InStd (q : BitVec 64) : Prop :=
  (0x9200 ≤ q.toNat ∧ q.toNat < 0x9400) ∨ (0x300000C8 ≤ q.toNat ∧ q.toNat < 0x300000F0)

def okStd (r : BitVec 64 × Nat) : Bool := decide ((0x9200 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x9400) ∨
  (0x300000C8 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x300000F0))

theorem std_in {r : BitVec 64 × Nat} (h : okStd r = true) {q : BitVec 64} (hq : InRange r.1 r.2 q) : InStd q := by
  rw [okStd, decide_eq_true_eq] at h
  have e : r.1 = BitVec.ofNat 64 r.1.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e] at hq
  have := in_nat hq (by omega)
  unfold InStd
  omega

theorem topoStatics_eq : topoStatics (σJ.tls 0) = [(0x9310#64, 12), (0x9320#64, 1), (0x300000D8#64, 24),
    (0x9328#64, 8), (0x9330#64, 8), (0x9338#64, 1), (0x9339#64, 1)] := by
  have h1 : addrOf envLockLabel = 0x9310#64 := host_envLock
  have h2 : addrOf statxStateLabel = 0x9320#64 := host_sec 16 (by decide +kernel)
  have h3 : addrOf keysDtpoffLabel = 0xD8#64 := host_sec 21 (by decide +kernel)
  have h4 : addrOf hrkOsFunctions = 0x9328#64 := host_sec 17 (by decide +kernel)
  have h5 : addrOf hrkDevice = 0x9330#64 := host_device
  have h6 : addrOf hrkAvail = 0x9338#64 := host_sec 19 (by decide +kernel)
  have h7 : addrOf hrkInsecure = 0x9339#64 := host_sec 20 (by decide +kernel)
  have h8 : σJ.tls 0 + 0xD8#64 = 0x300000D8#64 := by decide
  show [(addrOf envLockLabel, 12), (addrOf statxStateLabel, 1), (σJ.tls 0 + addrOf keysDtpoffLabel, 24),
    (addrOf hrkOsFunctions, 8), (addrOf hrkDevice, 8), (addrOf hrkAvail, 1), (addrOf hrkInsecure, 1)] = _
  rw [h1, h2, h3, h4, h5, h6, h7, h8]

theorem kept_eq : topoKeptStatics (σJ.tls 0) = [(0x9300#64, 8), (0x9308#64, 8), (0x300000C8#64, 16)] := by
  have h5 : σJ.tls 0 + 0xC8#64 = 0x300000C8#64 := by decide
  rw [topoKeptStatics, spawnHooksCell, host_spawnMin, host_dlsym, host_spawnHooks, h5]

theorem spawn_eq : spawnStatics (σJ.tls 0) = [(0x9300#64, 8), (0x9308#64, 8), (0x9310#64, 12), (0x300000C8#64, 16),
    (0x9200#64, 8), (0x9208#64, 16), (0x9218#64, 8), (0x9220#64, 8)] := by
  have h5 : σJ.tls 0 + 0xC8#64 = 0x300000C8#64 := by decide
  rw [spawnStatics, spawnHooksCell, host_starts, host_spawnMin, host_dlsym, host_envLock, host_spawnHooks, h5]
  rfl

/-- Statics of the witness are ready, off what is not among them. -/
theorem ready (b : Bool) {rs : List (BitVec 64 × Nat)} {R : BitVec 64 → Prop} (h : ∀ r ∈ rs, okStd r = true)
    (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hR : ∀ r ∈ rs, ∀ q, InRange r.1 r.2 q → ¬ R q) :
    StaticsReady 64 σJ rs R (mJ b) := by
  have hs : ∀ r ∈ rs, r.1.toNat + r.2 ≤ 0x300000F0 := fun r hr ↦ by
    have := h r hr
    rw [okStd, decide_eq_true_eq] at this
    omega
  refine ⟨fun r hr ↦ ⟨fun i hi ↦ mem_some b ?_, ?_, gotApart fun q hq ↦ ?_⟩, hp, fun r hr q hq ↦ ⟨fun hc ↦ ?_,
    not_own ?_, hR r hr q hq⟩⟩
  · have := hs r hr
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · have := hs r hr
    unfold NoWrap; omega
  · have := std_in (h r hr) hq
    unfold InStd at this
    omega
  · have := std_in (h r hr) hq
    have := scrRet hc
    unfold InStd at *
    omega
  · have := std_in (h r hr) hq
    unfold InStd at this
    omega

theorem topo_std : ∀ r ∈ topoStatics (σJ.tls 0), okStd r = true := by rw [topoStatics_eq]; decide
theorem kept_std : ∀ r ∈ topoKeptStatics (σJ.tls 0), okStd r = true := by rw [kept_eq]; decide
theorem spawn_std : ∀ r ∈ spawnStatics (σJ.tls 0), okStd r = true := by rw [spawn_eq]; decide

theorem not_statics {rs : List (BitVec 64 × Nat)} (h : ∀ r ∈ rs, okStd r = true) {q : BitVec 64} (hq : InImg q) :
    ¬ InStatics rs q := fun ⟨r, hr, hin⟩ ↦ by
  have := std_in (h r hr) hin
  unfold InStd at this
  unfold InImg at hq
  omega

theorem topo_in {q : BitVec 64} (h : InRange (addrOf topologyLabel) 24 q) : 0x8000 ≤ q.toNat ∧ q.toNat < 0x8018 := by
  rw [host_topo] at h
  exact in_nat (A := 0x8000) h (by decide)

theorem pool_in {n : Nat} (hn : n ≤ 16) {q : BitVec 64} (h : InRange (addrOf poolLabel) n q) :
    0x8800 ≤ q.toNat ∧ q.toNat < 0x8810 := by
  rw [host_pool] at h
  have := in_nat (A := 0x8800) h (by omega)
  omega

theorem panic_in {q : BitVec 64} (h : InRange (addrOf globalPanicCountLabel) 8 q) : 0x9800 ≤ q.toNat ∧ q.toNat < 0x9808 := by
  rw [host_panic] at h
  exact in_nat (A := 0x9800) h (by decide)

theorem word_in {q : BitVec 64} (h : InRange (addrOf topologyLabel + 16#64) 4 q) : 0x8010 ≤ q.toNat ∧ q.toNat < 0x8014 := by
  rw [host_topo] at h
  exact in_nat (A := 0x8010) h (by decide)

theorem pword_in {q : BitVec 64} (h : InRange (addrOf poolLabel + 8#64) 4 q) : 0x8808 ≤ q.toNat ∧ q.toNat < 0x880C := by
  rw [host_pool] at h
  exact in_nat (A := 0x8808) h (by decide)

/-- A byte of the image is none of the stack, the runtime, `TOPOLOGY` or `POOL`. -/
theorem InImg.off {b : Bool} {q : BitVec 64} (h : InImg q) : ¬ scratchRet (mJ b) 64 q ∧ ¬ σJ.own q ∧
    ¬ InRange (addrOf topologyLabel) 24 q ∧ ¬ InRange (addrOf poolLabel) 16 q := by
  unfold InImg at h
  refine ⟨fun hs ↦ ?_, not_own ?_, fun ht ↦ ?_, fun hp ↦ ?_⟩
  · have := scrRet hs; omega
  · omega
  · have := topo_in ht; omega
  · have := pool_in (Nat.le_refl _) hp; omega

/-- A byte of the image is none of the runtime's. -/
theorem InImg.notOwn {q : BitVec 64} (h : InImg q) : ¬ σJ.own q := (h.off (b := true)).2.1

theorem stdUsable (b : Bool) : StdUsable (σJ.tls 0) (mem b) := by
  unfold StdUsable spawnHooksCell
  rw [host_envLock, host_dlsym, host_spawnHooks, host_spawnMin,
    show σJ.tls 0 + 0xC8#64 = BitVec.ofNat 64 0x300000C8 by decide,
    show BitVec.ofNat 64 0x300000C8 + 8#64 = BitVec.ofNat 64 0x300000D0 by decide]
  exact ⟨word b (A := 0x9310) (by decide +kernel), .inl (word b (A := 0x9308) (by decide +kernel)),
    word b (A := 0x300000C8) (by decide +kernel), ⟨1, Nat.le_refl _, word b (A := 0x300000D0) (by decide +kernel)⟩,
    .inl (word b (A := 0x9300) (by decide +kernel))⟩

theorem vtable (b : Bool) {vt cl : Label} {w : BitVec 64}
    (h : (isImg cl && (isImg vt && okWord (imgAt vt + 32) 8 (imgAt cl))) = true)
    (h' : (isImg vt && okAt (imgAt vt + 32) 8) = true) (hw : ∀ q, InRange w 4 q → q.toNat < 0xA000) :
    OnceVtable 64 σJ vt cl w (mJ b) := by
  obtain ⟨-, r2, r3⟩ := reg_at b h'
  refine ⟨wordF b h, r2, fun q hq ↦ ⟨(r3 q hq).off (b := b) |>.1, (r3 q hq).notOwn, fun hc ↦ ?_⟩⟩
  have h1 := r3 q hq
  have := hw q hc
  unfold InImg at h1
  omega

/-! ## What `hashmap_random_keys` reads -/

theorem reads (b : Bool) : ∀ r ∈ hrkReads, Reg b r.1 r.2 := by
  intro r hr
  simp only [hrkReads, hrkLibcSyms, hrkImageReads, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reg_at b (o := 32) (by decide +kernel)
  · exact reg b (by decide +kernel)
  · exact (slot b (by decide +kernel)).1
  · exact (slot b (by decide +kernel)).1
  · exact (slot b (by decide +kernel)).1
  · exact (slot b (by decide +kernel)).1
  · exact reg b (by decide +kernel)
  · exact reg b (by decide +kernel)
  · exact reg b (by decide +kernel)

/-- What `hashmap_random_keys` writes is among `TOPOLOGY`'s statics. -/
theorem writes_eq : hrkWrites = [(0x9330#64, 8), (0x9338#64, 1), (0x9339#64, 1), (0x9328#64, 8)] := by
  have h4 : addrOf hrkOsFunctions = 0x9328#64 := host_sec 17 (by decide +kernel)
  have h5 : addrOf hrkDevice = 0x9330#64 := host_device
  have h6 : addrOf hrkAvail = 0x9338#64 := host_sec 19 (by decide +kernel)
  have h7 : addrOf hrkInsecure = 0x9339#64 := host_sec 20 (by decide +kernel)
  show [(addrOf hrkDevice, 8), (addrOf hrkAvail, 1), (addrOf hrkInsecure, 1), (addrOf hrkOsFunctions, 8)] = _
  rw [h4, h5, h6, h7]

theorem writes_std : ∀ r ∈ hrkWrites, okStd r = true := by rw [writes_eq]; decide

/-- Regions without a common byte are apart. -/
theorem apart_of_disjoint {a c : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hc : NoWrap c k) (hn : 0 < n) (hk : 0 < k)
    (h : ∀ q, InRange a n q → ¬ InRange c k q) : Apart a n c k := by
  unfold NoWrap at ha hc
  unfold Apart
  by_cases h1 : a.toNat ≤ c.toNat
  · refine .inl (Nat.le_of_not_lt fun h2 ↦ h c ?_ ?_)
    · unfold InRange; bv_omega
    · unfold InRange; bv_omega
  · refine .inr (Nat.le_of_not_lt fun h2 ↦ h a ?_ ?_)
    · unfold InRange; bv_omega
    · unfold InRange; bv_omega

theorem randomInit (b : Bool) : RandomInit 64 σJ (mJ b) := by
  have e5 : (Kraken.label! hrkDevice).toBitVec = BitVec.ofNat 64 0x9330 := host_device
  have e6 : (Kraken.label! hrkAvail).toBitVec = BitVec.ofNat 64 0x9338 := host_sec 19 (by decide +kernel)
  have e7 : (Kraken.label! hrkInsecure).toBitVec = BitVec.ofNat 64 0x9339 := host_sec 20 (by decide +kernel)
  have hw := ready b (R := fun _ ↦ False) writes_std (by rw [writes_eq]; unfold Apart; decide) fun _ _ _ _ h ↦ h
  have pos : ∀ r ∈ hrkReads, 0 < r.2 := by
    intro r hr
    simp only [hrkReads, hrkLibcSyms, hrkImageReads, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have wpos : ∀ r ∈ hrkWrites, 0 < r.2 := by rw [writes_eq]; decide
  refine ⟨⟨⟨1, Nat.le_refl _, ?_⟩, ⟨1, Nat.le_refl _, ?_⟩, .inl ?_⟩, wordF b (o := 32) (by decide +kernel),
    wordF b (o := 16) (by decide +kernel), ⟨fun l hl ↦ ?_, .inl (slot b (by decide +kernel)).2⟩, hw.2.1,
    fun w hm r hr ↦ apart_of_disjoint (hw.1 w hm).2.1 (reads b r hr).2.1 (wpos w hm) (pos r hr) fun q hq hc ↦ ?_,
    fun r hr ↦ ?_, by rw [rsp_mJ]; decide, fun w hm ↦ (hw.1 w hm).2.2, (slot b (by decide +kernel)).2,
    jump b (by decide +kernel), jump b (by decide +kernel), (reg b (by decide +kernel)).1,
    (reg b (by decide +kernel)).1, fun h0 ↦ ?_⟩
  · rw [e6]; exact word b (by decide +kernel)
  · rw [e7]; exact word b (by decide +kernel)
  · rw [e5]; exact word b (by decide +kernel)
  · simp only [hrkLibcSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact (slot b (by decide +kernel)).2
    · exact (slot b (by decide +kernel)).2
  · have h1 := std_in (writes_std w hm) hq
    have h2 := (reads b r hr).2.2 q hc
    unfold InStd at h1
    unfold InImg at h2
    omega
  · rcases List.mem_append.mp hr with hr | hr
    · refine ⟨(hw.1 r hr).2.1, fun i hi ↦ ?_⟩
      have := hw.2.2 r hr _ (inRange_ofNat hi (by have := (hw.1 r hr).2.1; unfold NoWrap at this; omega))
      exact ⟨this.1, this.2.1⟩
    · obtain ⟨-, h2, h3⟩ := reads b r hr
      refine ⟨h2, fun i hi ↦ ?_⟩
      have := (h3 _ (inRange_ofNat hi (by unfold NoWrap at h2; omega))).off (b := b)
      exact ⟨this.1, this.2.1⟩
  · have h1 := (img (l := hrkPathError) (by decide +kernel)).2
    rw [h0] at h1
    exact absurd h1 (by decide +kernel)

/-! ## What `TOPOLOGY`'s setup reads -/

theorem topoReg (b : Bool) : ∀ r ∈ topoImageReads, Reg b r.1 r.2 := by
  intro r hr
  have h1 : ∀ l ∈ topoLibcSyms ++ ["statx"], okSlot l = true := by decide +kernel
  have h2 : ∀ x ∈ topoImageOwn ++ topoImageCallees, (isImg x.1 && okAt (imgAt x.1) x.2) = true := by decide +kernel
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact (slot b (h1 l hl)).1
    · rw [List.mem_singleton] at hr
      subst hr
      exact reg b (by decide +kernel)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact reg b (h2 x hx)

theorem topoImage (b : Bool) : TopoImage 64 σJ (σJ.tls 0) (mJ b) := by
  have h1 : ∀ l ∈ topoLibcSyms, okSlot l = true := by decide +kernel
  have h2 : ∀ l ∈ topoAligned16, isImg l = true ∧ imgAt l % 16 = 0 := by decide +kernel
  have h3 : ∀ l ∈ topoMessages, isImg l = true ∧ imgAt l % 4 = 0 := by decide +kernel
  have h4 : ∀ l ∈ topoMountLabels, (isImg l && okWord (imgAt l + 1) 1 115) = true := by decide +kernel
  have h5 : ∀ i (h : i < topoMountFns.length), (isImg topoMountFns[i] &&
      (isImg topoMountTable && okWord (imgAt topoMountTable + 8 * i) 8 (imgAt topoMountFns[i]))) = true := by
    decide +kernel
  have h6 : ∀ s ∈ topoStrings, (isImg s.1 && okBytes (imgAt s.1) s.2) = true := by decide +kernel
  have h7 : ∀ v ∈ topoVectors, (isImg v.1 && okWord (imgAt v.1) 8 v.2.1) = true ∧
      (isImg v.1 && okWord (imgAt v.1 + 8) 8 v.2.2) = true := by decide +kernel
  have h8 : ∀ i < 3, (isImg topoEmptySet && okWord (imgAt topoEmptySet + 8 * (i + 1)) 8 0) = true := by decide +kernel
  refine ⟨fun r hr ↦ ?_, fun l hl ↦ (slot b (h1 l hl)).2, .inl (slot b (by decide +kernel)).2,
    wordL b (o := 8) (by decide +kernel), fun l hl ↦ ?_, ?_, fun l hl ↦ ?_, fun l hl ↦ ?_, fun i hi ↦ wordF b (h5 i hi),
    bytesL b (by decide +kernel), bytesL b (by decide +kernel), bytesL b (by decide +kernel), fun s hs ↦ bytesL b (h6 s hs),
    fun v hv ↦ ⟨wordL0 b (h7 v hv).1, wordL b (o := 8) (h7 v hv).2⟩, wordF b (o := 24) (by decide +kernel),
    fun i hi ↦ wordL b (h8 i hi), wordF b (o := 8) (by decide +kernel), jump b (by decide +kernel),
    jump b (by decide +kernel)⟩
  · obtain ⟨r1, r2, r3⟩ := topoReg b r hr
    exact ⟨r1, r2, fun q hq ↦ ⟨(r3 q hq).off (b := b) |>.1, (r3 q hq).notOwn, (r3 q hq).off (b := b) |>.2.2.1,
      not_statics topo_std (r3 q hq)⟩⟩
  · rw [(img (h2 l hl).1).2]; exact (h2 l hl).2
  · rw [(img (l := ".LCPI584_9") (by decide +kernel)).2]; decide +kernel
  · rw [(img (h3 l hl).1).2]; exact (h3 l hl).2
  · have h := wordL b (o := 1) (h4 l hl)
    have h' := h.2
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h.1 0 (by decide))
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hx
    have h9 := h4 l hl
    simp only [okWord, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h9
    have h10 := h9.2.2 0 (by decide)
    show (mem b).get? _ = _
    rw [(img h9.1).1, ← BitVec.ofNat_add, mem_get, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := h9.2.1.2; simp at this; omega),
      ite_eq_left (by have := h9.2.1.2; simp at this; omega)]
    cases b
    · exact congrArg some h10.1
    · exact congrArg some h10.2

/-- **`TOPOLOGY`'s contract applies** on this host at both states. -/
theorem topology_applies (h : TopologyInitSpec (wrt 64) 64 (BitVec.ofNat 64 tlsBase)) (b : Bool) :
    ∃ Q, Eventually (step1 Host.exe) Q ⟨mJ b, Kraken.label! topologyInitLabel⟩ := by
  refine ⟨_, h σJ (mJ b) ⟨rtPre b, (heapInv b).tls0, ?_, ?_, fun q hq ↦ ?_, gotApart fun q hq ↦ ?_, ?_,
    ready b topo_std (by rw [topoStatics_eq]; unfold Apart; decide) fun r hr q hq hc ↦ ?_,
    ready b kept_std (by rw [kept_eq]; unfold Apart; decide) fun r hr q hq hc ↦ ?_, stdUsable b,
    vtable b (by decide +kernel) (by decide +kernel) fun q hq ↦ ?_, randomInit b, topoImage b, ?_, ?_, rfl, by rw [rsp_mJ]; decide⟩⟩
  · rw [host_topo]; exact mapped b (A := 0x8000) (by decide)
  · rw [host_topo]; unfold NoWrap; decide
  · have h1 := topo_in hq
    refine ⟨fun hs ↦ ?_, not_own (.inl (by omega)), fun r hr hc ↦ ?_⟩
    · have := scrRet hs; omega
    · have := (reads b r hr).2.2 q hc
      unfold InImg at this
      omega
  · have := topo_in hq; omega
  · cases b
    · refine .inl ?_
      rw [host_topo]
      exact wordB false (A := 0x8010) (n := 4) (v := 3) (by decide +kernel)
    · refine .inr ⟨2, by decide, ?_⟩
      unfold TopologyAt
      rw [host_topo]
      exact ⟨2, 0, wordB true (A := 0x8000) (by decide +kernel), wordB true (A := 0x8008) (by decide +kernel),
        wordB true (A := 0x8010) (by decide +kernel), rfl, by decide⟩
  · have h1 := std_in (topo_std r hr) hq
    unfold InStd at h1
    rcases hc with hc | ⟨r', hr', hc⟩
    · have := topo_in hc; omega
    · have := (reads b r' hr').2.2 q hc
      unfold InImg at this
      omega
  · have h1 := std_in (kept_std r hr) hq
    rcases hc with hc | ⟨r', hr', hc⟩
    · have := topo_in hc
      unfold InStd at h1
      omega
    · rw [kept_eq] at hr
      rw [topoStatics_eq] at hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hr'
      rcases hr with rfl | rfl | rfl <;> rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (have h2 := in_nat hq (by decide); have h3 := in_nat hc (by decide); omega)
  · have := word_in hq; omega
  · obtain ⟨⟨r1, r2, r3⟩, -⟩ := slot b (l := "__errno_location") (by decide +kernel)
    exact ⟨r1, r2, fun i hi ↦ (r3 _ (inRange_ofNat hi (by unfold NoWrap at r2; omega))).off (b := b) |>.1⟩
  · obtain ⟨⟨-, r2, r3⟩, -⟩ := slot b (l := "__errno_location") (by decide +kernel)
    refine apart_of_disjoint (by rw [host_topo]; unfold NoWrap; decide) r2 (by decide) (by decide) fun q hq hc ↦ ?_
    exact (r3 q hc).off (b := b) |>.2.2.1 hq

/-! ## What the pool's setup reads -/

/-- A region of the image is off all that a setup that spawns writes. -/
theorem Reg.pool {b : Bool} {a : BitVec 64} {n : Nat} (h : Reg b a n) : ∀ q, InRange a n q →
    ¬ scratchRet (mJ b) 64 q ∧ ¬ σJ.own q ∧ ¬ InStatics (spawnStatics (σJ.tls 0)) q ∧ ¬ InRange (addrOf poolLabel) 16 q :=
  fun q hq ↦ ⟨(h.2.2 q hq).off (b := b) |>.1, (h.2.2 q hq).notOwn, not_statics spawn_std (h.2.2 q hq),
    (h.2.2 q hq).off (b := b) |>.2.2.2⟩

theorem spawnHooksIndex (b : Bool) : SpawnHooksIndex 64 σJ (σJ.tls 0) (mJ b) := by
  have h : Reg b (addrOf spawnHooksTlsIndexLabel) 16 := reg b (by decide +kernel)
  exact ⟨h.1, h.2.1, wordL b (o := 8) (by decide +kernel), h.pool⟩

theorem poolSlots (b : Bool) : PoolSlots 64 σJ (σJ.tls 0) (mJ b) := by
  have h1 : ∀ l ∈ poolLibcSyms ++ workerLibcSyms, okSlot l = true := by decide +kernel
  exact fun l hl ↦ ⟨(slot b (h1 l hl)).2, (slot b (h1 l hl)).1.2.1, (slot b (h1 l hl)).1.pool⟩

theorem poolImage (b : Bool) : PoolImage 64 σJ (σJ.tls 0) (mJ b) := by
  have h1 : ∀ x ∈ poolConsts, (isImg x.1 && okAt (imgAt x.1) x.2) = true := by decide +kernel
  refine ⟨fun r hr ↦ ⟨(reg b (h1 r hr)).1, (reg b (h1 r hr)).2.1, (reg b (h1 r hr)).pool⟩, bytesL b (by decide +kernel),
    bytesL b (by decide +kernel), bytesL b (by decide +kernel), bytesL b (by decide +kernel),
    wordF b (o := 24) (by decide +kernel), ?_, ?_⟩
  · have e : (addrOf ".LCPI1071_0").toNat = imgAt ".LCPI1071_0" := (img (by decide +kernel)).2
    rw [e]; decide +kernel
  · have e : (addrOf hrkPathError).toNat = imgAt hrkPathError := (img (by decide +kernel)).2
    rw [e]; decide +kernel

theorem workerReg (b : Bool) : ∀ r ∈ workerConsts ++ (addrOf spawnHooksTlsIndexLabel, 16) ::
    workerLibcSyms.map (fun l ↦ (gotAddr l, 8)), Reg b r.1 r.2 := by
  intro r hr
  have h1 : ∀ l ∈ workerLibcSyms, okSlot l = true := by decide +kernel
  rcases List.mem_append.mp hr with hr | hr
  · simp only [workerConsts, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact reg b (by decide +kernel)
    · exact reg b (by decide +kernel)
    · exact reg b (by decide +kernel)
    · exact reg b (by decide +kernel)
    · exact (slot b (by decide +kernel)).1
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact reg b (by decide +kernel)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact (slot b (h1 l hl)).1

theorem workerImage (b : Bool) : WorkerImage 64 σJ (σJ.tls 0) (mJ b) := by
  refine ⟨fun r hr ↦ ?_, wordL b (o := 8) (by decide +kernel), wordL b (o := 8) (by decide +kernel),
    wordF b (o := 24) (by decide +kernel), wordF b (o := 32) (by decide +kernel), (slot b (by decide +kernel)).2,
    fun r hr ↦ gotApart fun q hq ↦ ?_, ?_⟩
  · have h := workerReg b r (List.mem_append_left _ hr)
    exact ⟨h.1, h.2.1, h.pool⟩
  · have := (workerReg b r hr).2.2 q hq
    unfold InImg at this
    omega
  · have e : addrOf dtorsKeyLabel = 0x9208#64 := host_sec 9 (by decide +kernel)
    rw [e]; decide

theorem cxa_linked : CxaThreadAtexitLinked := by
  obtain ⟨k, hp⟩ := host_libc
  intro h0
  have e : Kraken.label! "__cxa_thread_atexit_impl" = Host.addrOf (k + off 56) := lbl hp (i := 56) rfl
  rw [e] at h0
  exact host_addr_ne (k + off 56) (Int64.toBitVec_inj.mp (h0.trans (by decide : (0 : BitVec 64) = (0 : Int64).toBitVec)))

/-- `SCRATCH` is at `@DTPOFF` `0`. -/
theorem scratch_off : ScratchDtpoff 0 := by
  have h := (img (l := scratchDtpoffLabel) (by decide +kernel)).1
  rw [show imgAt scratchDtpoffLabel = 0 by decide +kernel] at h
  exact h.symm

/-- No worker yet. -/
theorem no_worker (i : Nat) (h : 0 < i) : σJ.tls i = 0 := by
  show wtls 0 i = 0
  unfold wtls
  rw [ite_eq_right (Nat.pos_iff_ne_zero.mp h), ite_eq_right fun h ↦ h.2 rfl]
  rfl

/-- **The pool's setup's precondition** holds on this host at `mJ true`, for two threads, with `SCRATCH` at `@DTPOFF` `0`. -/
theorem pool_pre : PoolInitPre (wrt 64) 64 (BitVec.ofNat 64 tlsBase) 0 σJ 2 (mJ true) := by
  refine ⟨rtPre _, (heapInv true).tls0, no_worker, fun q hq ↦ ?_, ?_, by decide, ?_, ?_, ⟨?_, fun q hq ↦ ?_, fun q hq ↦ ?_,
    fun q hq ↦ ?_⟩, vtable _ (by decide +kernel) (by decide +kernel) fun q hq ↦ ?_, ?_, ?_, fun q hq ↦ ?_,
    gotApart fun q hq ↦ ?_, fun _ ↦ ⟨cxa_linked, scratch_off, stdUsable _,
      ready _ spawn_std (by rw [spawn_eq]; unfold Apart; decide +kernel) fun r hr q hq hc ↦ ?_, spawnHooksIndex _, poolSlots _,
      poolImage _, workerImage _⟩, ?_, ?_, rfl, by decide⟩
  · rw [host_wid, show BitVec.ofNat 64 tlsBase + 0x80#64 = BitVec.ofNat 64 0x30000080 by decide] at hq
    have h1 := in_nat hq (by decide)
    refine ⟨mem_some true (by omega), not_own (.inr (by omega)), fun l hl hc ↦ ?_⟩
    obtain ⟨a, ha, hn, e⟩ := host_startStatics l hl
    rw [e] at hc
    have := in_nat hc (by omega)
    omega
  · unfold TopologyAt
    rw [host_topo]
    exact ⟨2, 0, wordB true (A := 0x8000) (by decide +kernel), wordB true (A := 0x8008) (by decide +kernel),
      wordB true (A := 0x8010) (by decide +kernel), rfl, by decide⟩
  · unfold PoolUninit
    rw [host_pool]
    exact word true (A := 0x8808) (by decide +kernel)
  · unfold NoPanic
    rw [host_panic]
    exact word true (A := 0x9800) (by decide +kernel)
  · rw [host_topo]; unfold NoWrap; decide
  · have h1 := topo_in (Nat.lt_of_lt_of_le hq (by decide))
    refine ⟨fun hs ↦ ?_, not_own (.inl (by omega)), fun hc ↦ ?_⟩
    · have := scrRet hs; omega
    · have := pool_in (n := poolStaticBytes) (by decide) hc; omega
  · have := pool_in (n := poolStaticBytes) (by decide) hq
    exact not_own (.inl (by omega))
  · have h1 := panic_in hq
    refine ⟨fun hs ↦ ?_, not_own (.inl (by omega)), fun hc ↦ ?_⟩
    · have := scrRet hs; omega
    · have := pool_in (n := poolStaticBytes) (by decide) hc; omega
  · have := pword_in hq; omega
  · rw [host_pool]; exact mapped _ (A := 0x8800) (by decide)
  · rw [host_pool]; unfold NoWrap; decide
  · have h1 := pool_in (Nat.le_refl _) hq
    exact ⟨fun hs ↦ by have := scrRet hs; omega, not_own (.inl (by omega))⟩
  · have := pool_in (Nat.le_refl _) hq; omega
  · have h1 := std_in (spawn_std r hr) hq
    unfold InStd at h1
    rcases hc with hc | hc | hc | hc
    · have := pool_in (Nat.le_refl _) hc; omega
    · have := topo_in hc; omega
    · have := panic_in hc; omega
    · have := (reg_at true (l := poolOnceVtableLabel) (o := 32) (n := 8) (by decide +kernel)).2.2 q hc
      unfold InImg at this
      omega
  · obtain ⟨⟨r1, r2, r3⟩, -⟩ := slot true (l := "__errno_location") (by decide +kernel)
    exact ⟨r1, r2, fun i hi ↦ (r3 _ (inRange_ofNat hi (by unfold NoWrap at r2; omega))).off (b := true) |>.1⟩
  · obtain ⟨⟨-, r2, r3⟩, -⟩ := slot true (l := "__errno_location") (by decide +kernel)
    refine apart_of_disjoint (by rw [host_pool]; unfold NoWrap; decide) r2 (by decide) (by decide) fun q hq hc ↦ ?_
    exact (r3 q hc).off (b := true) |>.2.2.2 hq

/-- **The pool's contract applies** there. -/
theorem pool_applies (h : PoolInitSpec (wrt 64) 64 (BitVec.ofNat 64 tlsBase) 0) :
    ∃ Q, Eventually (step1 Host.exe) Q ⟨mJ true, Kraken.label! poolInitLabel⟩ := ⟨_, h σJ 2 (mJ true) pool_pre⟩

/-! ## The other contracts, on the same host -/

/-- `WORKER_ID`'s word in the dispatcher's block. -/
abbrev cellJ : BitVec 64 := BitVec.ofNat 64 tlsBase + addrOf workerIdDtpoffLabel

/-- **The contracts besides the setups' and `drain`'s** hold for the same runtime, stack budget and thread block. -/
theorem others_hold : RuntimeFits (wrt 64) 64 ∧ cellJ = BitVec.ofNat 64 tlsBase + addrOf workerIdDtpoffLabel ∧
    MemcpySpec 64 ∧ MemmoveSpec 64 ∧ MemsetSpec 64 ∧ BcmpSpec 64 ∧ MallocSpec (wrt 64) 64 ∧ PosixMemalignSpec (wrt 64) 64 ∧ FreeSpec (wrt 64) 64 ∧
    ReallocSpec (wrt 64) 64 ∧ CallocSpec (wrt 64) 64 ∧ FutexWakeSpec 64 ∧
    TlsGetAddrSpec (wrt 64) 64 (BitVec.ofNat 64 tlsBase) ∧ PltJmp "__tls_get_addr" ∧ Log10Spec 64 ∧
    CxaThreadAtexitSpec (wrt 64) 64 ∧ OnceCallSpec (wrt 64) 64 ∧ EnvVarDbgProfSpec (wrt 64) 64 := by
  obtain ⟨_, hp⟩ := host_libc
  obtain ⟨_, hmc⟩ := host_memcpy
  obtain ⟨_, hms⟩ := host_memset
  exact ⟨⟨Nat.le_refl _, host_current.symm, fun _ => trivial⟩, rfl, memcpy_contract host_dfKept (Mem.Memcpy.memcpy_spec hmc), memmove_spec hp host_dfKept, memset_contract host_dfKept (Mem.Memset.memset_spec hms), bcmp_spec hp, malloc_spec hp host_dfKept,
    posixMemalign_spec hp host_dfKept, free_spec hp host_dfKept, realloc_spec hp host_dfKept (Mem.Memcpy.memcpy_spec hmc),
    calloc_spec hp host_dfKept (Mem.Memset.memset_spec hms), futexWake_spec hp host_dfKept,
    tlsGetAddr_spec hp host_dfKept (wrt 64), tlsGetAddr_plt hp, log10_spec hp, cxaThreadAtexit_spec hp host_dfKept,
    onceCall_spec hp host_dfKept, envVarDbgProf_spec hp host_dfKept⟩

#guard_axioms topology_applies
#guard_axioms pool_applies
#guard_axioms others_hold

end ProverAsm.Runtime.LibcWitness.SetupJoint

end
