module

public import ProverAsm.Runtime.LibcWitness.Bcmp
public import ProverAsm.Runtime.Bytes

/-!
# The witness's runtime

`wrt S`: the runtime of the witness's C library, with `S` bytes of stack for each call. Its invariant
(`HeapInv`) says that the bump word at `bumpAddr` holds `h`, a multiple of 16 in the heap; the
runtime owns the bump word and the 8 bytes after it (`thrW`), every heap byte from `h` on (all of them mapped), worker `1`'s `CURRENT` and the header of every
block ever handed out (the 8 bytes below it, holding its size; each block lies below `h`), and
**nothing else**. The headers are found from the heap's start on, each block's size giving the next
one's place (`Walk`), so memory alone says what the runtime owns (`HeapInv.own_iff`): no two states of
the runtime fit one memory with different bytes in `own`. The invariant also says where the
threads' blocks of thread-local storage and their records are (`wtls`, `wthr`), by the word at `thrW`, and that a
worker's `CURRENT` (`cells`, 8 bytes that the runtime owns too) holds its record's address plus 16: here a worker has started when the
pool's setup returns. So `Runtime.inv_rec` holds by its first case. It reads memory only where the runtime owns
it, so it survives every write elsewhere.
`TOPOLOGY` and `POOL` are the program's statics, not the runtime's.

An allocation of `n` bytes at `h` hands out `q = h + 16`, its header at `h + 8`, and moves the
bump word up to `h + 16 + n` rounded up to 16 (`bumpNext`): `grant σ q n` is the state after, the
block no longer the runtime's and now live, the bytes around it that fill the 16-byte grid
(`Pad`) nobody's.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

@[expose] public section

/-- The bump word's address. -/
abbrev bumpW : BitVec 64 := BitVec.ofNat 64 bumpAddr

/-- `TOPOLOGY`'s and `POOL`'s addresses in the witness host. -/
abbrev topoW : BitVec 64 := 0x8000#64
abbrev poolW : BitVec 64 := 0x8800#64

/-- `GLOBAL_PANIC_COUNT`'s address in the witness host, outside the runtime's memory. -/
abbrev panicW : BitVec 64 := 0x9800#64

/-- The runtime's GOT slots' address in the witness host, outside the runtime's memory. -/
abbrev gotW : BitVec 64 := 0xA000#64

theorem toNat_rsv {b : BitVec 64} {i : Nat} (hb : b.toNat + i < 2 ^ 64) :
    (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ hb

/-- Byte `i` of the `n` bytes from `a` is one of them. -/
theorem inRange_ofNat {a : BitVec 64} {n i : Nat} (hi : i < n) (hn : n ≤ 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]
  omega

/-- The bump value after an allocation of `n` bytes at `h`. -/
def bumpNext (h n : Nat) : Nat := (h + 16 + n + 15) / 16 * 16

/-- **The blocks from `a` to `h`**, in memory `d`: each has its size `n` in the 8 bytes at its start plus 8, and the
next one starts at `bumpNext`. `hs` lists the headers' addresses. -/
inductive Walk (d : DataMem) (h : Nat) : Nat → List Nat → Prop
  | nil : Walk d h h []
  | cons {a n : Nat} {hs : List Nat} (hw : WordAt d (BitVec.ofNat 64 (a + 8)) 8 n) (hle : bumpNext a n ≤ h)
      (rest : Walk d h (bumpNext a n) hs) : Walk d h a ((a + 8) :: hs)

/-- A byte of one of the headers `hs`. -/
def InHdr (hs : List Nat) (p : BitVec 64) : Prop := ∃ a ∈ hs, InRange (BitVec.ofNat 64 a) 8 p

theorem lt_bumpNext (a n : Nat) : a + 16 ≤ bumpNext a n := by unfold bumpNext; omega

/-- Each header is between the walk's ends. -/
theorem Walk.bounds {d : DataMem} {h a : Nat} {hs : List Nat} (w : Walk d h a hs) :
    ∀ b ∈ hs, a + 8 ≤ b ∧ b + 8 ≤ h := by
  induction w with
  | nil => exact fun _ hb => nomatch hb
  | @cons a n hs _ hle _ ih =>
    intro b hb
    have := lt_bumpNext a n
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · have := ih b hb
      omega

/-- A header's byte is between the bounds of the headers. -/
theorem InHdr.addr {hs : List Nat} {a h : Nat} (hb : ∀ b ∈ hs, a + 8 ≤ b ∧ b + 8 ≤ h) (hh : h < 2 ^ 64)
    {p : BitVec 64} (hp : InHdr hs p) : a + 8 ≤ p.toNat ∧ p.toNat < h := by
  obtain ⟨b, hbs, hp⟩ := hp
  have := hb b hbs
  have e : (BitVec.ofNat 64 b).toNat = b := by rw [BitVec.toNat_ofNat]; omega
  rw [Sym.inRange_iff (by rw [e]; omega), e] at hp
  omega

/-- The walk's memory is its headers'. -/
theorem Walk.frame {d d' : DataMem} {h a : Nat} {hs : List Nat} (w : Walk d h a hs)
    (he : ∀ p, InHdr hs p → d'.get? p = d.get? p) : Walk d' h a hs := by
  induction w with
  | nil => exact .nil
  | @cons a n hs hw hle _ ih =>
    refine .cons (hw.of_agree fun i hi => he _ ⟨a + 8, List.mem_cons_self, ?_⟩) hle
      (ih fun p ⟨b, hb, hp⟩ => he p ⟨b, List.mem_cons_of_mem _ hb, hp⟩)
    exact inRange_ofNat hi (by decide)

/-- One memory has one walk. -/
theorem Walk.unique {d : DataMem} {h a : Nat} {hs hs' : List Nat} (w : Walk d h a hs) (w' : Walk d h a hs') :
    hs = hs' := by
  induction w generalizing hs' with
  | nil =>
    cases w' with
    | nil => rfl
    | @cons _ n _ _ hle _ => have := lt_bumpNext h n; omega
  | @cons a n hs hw hle _ ih =>
    cases w' with
    | nil => have := lt_bumpNext h n; omega
    | cons hw' _ rest' =>
      obtain rfl := hw.2.symm.trans hw'.2
      rw [ih rest']

/-- One block more at the walk's end. -/
theorem Walk.snoc {d d' : DataMem} {h a n : Nat} {hs : List Nat} (w : Walk d h a hs)
    (he : ∀ p, InHdr hs p → d'.get? p = d.get? p)
    (hw : WordAt d' (BitVec.ofNat 64 (h + 8)) 8 n) : Walk d' (bumpNext h n) a (hs ++ [h + 8]) := by
  induction w with
  | nil => exact .cons hw (Nat.le_refl _) .nil
  | @cons a k hs hwk hle _ ih =>
    refine .cons (hwk.of_agree fun i hi => he _ ⟨a + 8, List.mem_cons_self, ?_⟩)
      (by have := lt_bumpNext h n; omega) (ih fun p ⟨b, hb, hp⟩ => he p ⟨b, List.mem_cons_of_mem _ hb, hp⟩)
    exact inRange_ofNat hi (by decide)

/-- The address of the word that says where the workers' records are, after the bump word. -/
abbrev thrW : BitVec 64 := 0x10000008#64

/-- Each thread's block of thread-local storage, where the word at `thrW` is `v`: the dispatcher's at `tlsBase`, worker `1`'s 64 bytes
above `v`; `0` where there is no thread: every worker if `v` is `0`, and the workers from `2` on. -/
def wtls (v i : Nat) : BitVec 64 := BitVec.ofNat 64 (if i = 0 then tlsBase else if i = 1 ∧ v ≠ 0 then v + 64 else 0)

/-- Each worker's record, where the word at `thrW` is `v`: worker `1`'s at `v`. -/
def wthr (v i : Nat) : BitVec 64 := BitVec.ofNat 64 (v + 0x200 * (i - 1))

/-- `CURRENT`'s `@DTPOFF` in the witness host. -/
abbrev curW : BitVec 64 := 0x98#64

/-- The address of worker `1`'s `CURRENT`, where the word at `thrW` is `v`: `0x98` bytes into its block of thread-local storage. -/
def cells (v : Nat) : List Nat := if v = 0 then [] else [v + 0xD8]

/-- The word at `thrW`. -/
def thrOf (d : DataMem) : Nat := wordOf d thrW 8

/-- The heap's state at bump value `h`. -/
structure HeapInv (σ : RtState) (d : DataMem) (h : Nat) : Prop where
  bump : WordAt d bumpW 8 h
  lo : heapStart ≤ h
  hi : h ≤ heapEnd
  al : h % 16 = 0
  ownBump : ∀ i < 16, σ.own (bumpW + BitVec.ofNat 64 i)
  free : ∀ p : BitVec 64, h ≤ p.toNat → p.toNat < heapEnd → σ.own p ∧ (d.get? p).isSome
  live : ∀ b ∈ σ.live, heapStart + 16 ≤ b.1.toNat ∧ b.1.toNat ≤ h ∧
    WordAt d (b.1 - 8#64) 8 b.2 ∧ ∀ i < 8, σ.own (b.1 - 8#64 + BitVec.ofNat 64 i)
  owns : ∃ hs, Walk d h heapStart hs ∧
    ∀ p, σ.own p ↔ InRange bumpW 16 p ∨ (h ≤ p.toNat ∧ p.toNat < heapEnd) ∨ InHdr (cells (thrOf d) ++ hs) p
  threads : ∃ v, WordAt d thrW 8 v ∧ σ.tls = wtls v ∧ σ.thr = wthr v ∧
    (v ≠ 0 → heapStart + 8 ≤ v + 0xD8 ∧ v + 0xD8 + 8 ≤ h ∧ WordAt d (BitVec.ofNat 64 (v + 0xD8)) 8 (v + 16))

/-- A header's byte, among more headers. -/
theorem InHdr.right {hs : List Nat} (l : List Nat) {p : BitVec 64} (h : InHdr hs p) : InHdr (l ++ hs) p :=
  let ⟨a, ha, hr⟩ := h
  ⟨a, List.mem_append_right _ ha, hr⟩

/-- `HeapInv.owns` where no worker is there. -/
theorem owns_zero {o : BitVec 64 → Prop} {d : DataMem} {h : Nat} {hs : List Nat} (hz : WordAt d thrW 8 0) (w : Walk d h heapStart hs)
    (ho : ∀ p, o p ↔ InRange bumpW 16 p ∨ (h ≤ p.toNat ∧ p.toNat < heapEnd) ∨ InHdr hs p) :
    ∃ hs, Walk d h heapStart hs ∧
      ∀ p, o p ↔ InRange bumpW 16 p ∨ (h ≤ p.toNat ∧ p.toNat < heapEnd) ∨ InHdr (cells (thrOf d) ++ hs) p :=
  ⟨hs, w, by rw [thrOf, hz.2, show cells 0 = [] from rfl, List.nil_append]; exact ho⟩

/-- Worker `1`'s `CURRENT` is the runtime's. -/
theorem HeapInv.ownCur {σ : RtState} {d : DataMem} {h v : Nat} (hi : HeapInv σ d h) (hw : WordAt d thrW 8 v) (h0 : v ≠ 0)
    {q : BitVec 64} (hq : InRange (BitVec.ofNat 64 (v + 0xD8)) 8 q) : σ.own q := by
  obtain ⟨hs, -, ho⟩ := hi.owns
  refine (ho q).2 (.inr (.inr ⟨v + 0xD8, List.mem_append_left _ ?_, hq⟩))
  rw [thrOf, hw.2, cells, ite_eq_right h0]
  exact List.mem_singleton_self _

/-- Worker `1`'s `CURRENT` and the headers lie between the heap's start and the bump value. -/
theorem HeapInv.bounds {σ : RtState} {d : DataMem} {h : Nat} {hs : List Nat} (hi : HeapInv σ d h) (w : Walk d h heapStart hs) :
    ∀ a ∈ cells (thrOf d) ++ hs, heapStart + 8 ≤ a ∧ a + 8 ≤ h := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨v, hw, -, -, hc⟩ := hi.threads
    rw [thrOf, hw.2, cells] at ha
    by_cases h0 : v = 0
    · rw [ite_eq_left h0] at ha
      exact absurd ha List.not_mem_nil
    · rw [ite_eq_right h0, List.mem_singleton] at ha
      subst ha
      exact ⟨(hc h0).1, (hc h0).2.1⟩
  · exact w.bounds a ha

/-- The word at `thrW` stays where its bytes stay. -/
theorem HeapInv.thrOf_eq {σ : RtState} {d d' : DataMem} {h : Nat} (hi : HeapInv σ d h)
    (he : ∀ i < 8, d'.get? (thrW + BitVec.ofNat 64 i) = d.get? (thrW + BitVec.ofNat 64 i)) : thrOf d' = thrOf d := by
  obtain ⟨v, hw, -⟩ := hi.threads
  exact (hw.of_agree he).2.trans hw.2.symm

/-- The word at `thrW` is the runtime's. -/
theorem HeapInv.ownThr {σ : RtState} {d : DataMem} {h : Nat} (hi : HeapInv σ d h) {i : Nat} (h8 : i < 8) :
    σ.own (thrW + BitVec.ofNat 64 i) := by
  have := hi.ownBump (8 + i) (by omega)
  rwa [← addr_add, show bumpW + BitVec.ofNat 64 8 = thrW by decide] at this

/-- The dispatcher's block of thread-local storage is at `tlsBase`. -/
theorem HeapInv.tls0 {σ : RtState} {d : DataMem} {h : Nat} (hi : HeapInv σ d h) : σ.tls 0 = BitVec.ofNat 64 tlsBase := by
  obtain ⟨v, -, ht, -⟩ := hi.threads
  rw [ht]; rfl

/-- **Memory says what the runtime owns**: two states of the runtime that fit one memory own the same bytes. -/
theorem HeapInv.own_iff {σ σ' : RtState} {d : DataMem} {h h' : Nat} (hi : HeapInv σ d h) (hi' : HeapInv σ' d h')
    (p : BitVec 64) : σ.own p ↔ σ'.own p := by
  obtain rfl : h = h' := hi.bump.2.symm.trans hi'.bump.2
  obtain ⟨hs, w, ho⟩ := hi.owns
  obtain ⟨hs', w', ho'⟩ := hi'.owns
  obtain rfl := w.unique w'
  rw [ho, ho']

theorem HeapInv.frame {σ : RtState} {d d' : DataMem} {h : Nat} (hi : HeapInv σ d h)
    (he : ∀ p, σ.own p → d'.get? p = d.get? p) : HeapInv σ d' h where
  bump := hi.bump.of_agree fun i hi' => he _ (hi.ownBump i (by omega))
  lo := hi.lo
  hi := hi.hi
  al := hi.al
  ownBump := hi.ownBump
  free p h1 h2 := by
    obtain ⟨ho, hm⟩ := hi.free p h1 h2
    exact ⟨ho, by rw [he p ho]; exact hm⟩
  live b hb := by
    obtain ⟨h1, h2, h3, h4⟩ := hi.live b hb
    exact ⟨h1, h2, h3.of_agree fun i hi' => he _ (h4 i hi'), h4⟩
  owns := by
    obtain ⟨hs, w, ho⟩ := hi.owns
    refine ⟨hs, w.frame (fun p hp => he p ((ho p).2 (.inr (.inr (hp.right _))))), ?_⟩
    rw [hi.thrOf_eq fun i hi' => he _ (hi.ownThr hi')]
    exact ho
  threads := by
    obtain ⟨v, hw, h1, h2, hc⟩ := hi.threads
    exact ⟨v, hw.of_agree fun i hi' => he _ (hi.ownThr hi'), h1, h2, fun h0 => ⟨(hc h0).1, (hc h0).2.1,
      (hc h0).2.2.of_agree fun i hi' => he _ (hi.ownCur hw h0 (inRange_ofNat hi' (by decide)))⟩⟩

/-- **The heap's state names the real record of each worker** (`Runtime.inv_rec`): only worker `1` can be there, and its `CURRENT`, a word of
the runtime's memory, holds its record's address plus 16. -/
theorem HeapInv.record {σ : RtState} {d : DataMem} {h : Nat} (hi : HeapInv σ d h) {i : Nat} (h0 : 0 < i) (ht : σ.tls i ≠ 0) :
    ThreadRec curW σ d i := by
  obtain ⟨v, hw, h1, h2, hc⟩ := hi.threads
  have hiv : i = 1 ∧ v ≠ 0 := Classical.byContradiction fun hn => ht (by
    rw [h1, wtls, ite_eq_right (Nat.pos_iff_ne_zero.mp h0), ite_eq_right hn]; rfl)
  obtain ⟨rfl, hv⟩ := hiv
  have hlt : h ≤ 0x20000000 := hi.hi
  have hc1 := (hc hv).2.1
  have e : σ.tls 1 + curW = BitVec.ofNat 64 (v + 0xD8) := by
    rw [h1, wtls, ite_eq_right (by decide), ite_eq_left ⟨rfl, hv⟩, show curW = BitVec.ofNat 64 0x98 from rfl, ← BitVec.ofNat_add,
      show v + 64 + 0x98 = v + 0xD8 by omega]
  have e' : σ.thr 1 = BitVec.ofNat 64 v := by rw [h2, wthr, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  refine ⟨fun q hq => ?_, v + 16, by rw [e]; exact (hc hv).2.2, fun _ => ?_, fun h => by omega⟩
  · rw [e] at hq
    exact hi.ownCur hw hv hq
  · rw [e', show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
    omega

/-- **The witness's runtime**, `S` bytes of stack for each call. -/
def wrt (S : Nat) : Runtime where
  budget := S
  current := curW
  pre _ := True
  Inv σ d := ∃ h, HeapInv σ d h
  inv_frame _ _ _ := fun ⟨h, hi⟩ he => ⟨h, hi.frame he⟩
  inv_rec _ _ := fun ⟨_, hi⟩ _ h0 ht => hi.record h0 ht
  inv_tls _ _ _ := fun ⟨_, hi⟩ ⟨_, hi'⟩ _ _ _ => by
    obtain ⟨v, hw, h1, h2, -⟩ := hi.threads
    obtain ⟨v', hw', h1', h2', -⟩ := hi'.threads
    obtain rfl := hw.2.symm.trans hw'.2
    exact ⟨by rw [h1, h1'], by rw [h2, h2']⟩

/-- The bytes that an allocation of `n` bytes at `q` leaves to nobody: the 8 below the block's header, and those from
the block's end to the next multiple of 16. -/
def Pad (q : BitVec 64) (n : Nat) (p : BitVec 64) : Prop :=
  (q.toNat ≤ p.toNat + 16 ∧ p.toNat + 8 < q.toNat) ∨ (q.toNat + n ≤ p.toNat ∧ p.toNat < (q.toNat + n + 15) / 16 * 16)

/-- The state after handing out the `n` bytes at `q`. -/
def grant (σ : RtState) (q : BitVec 64) (n : Nat) : RtState :=
  ⟨fun p => σ.own p ∧ ¬ InRange q n p ∧ ¬ Pad q n p, (q, n) :: σ.live, σ.tls, σ.thr, σ.arg⟩

/-- What the runtime owns after an allocation of `n` bytes at `h`, by address. -/
theorem own_grant {o : BitVec 64 → Prop} {h n : Nat} {hs : List Nat} (hlo : heapStart ≤ h) (hal : h % 16 = 0)
    (hn : bumpNext h n ≤ heapEnd) (hb : ∀ a ∈ hs, heapStart + 8 ≤ a ∧ a + 8 ≤ h)
    (ho : ∀ p, o p ↔ InRange bumpW 16 p ∨ (h ≤ p.toNat ∧ p.toNat < heapEnd) ∨ InHdr hs p) (p : BitVec 64) :
    (o p ∧ ¬ InRange (BitVec.ofNat 64 (h + 16)) n p ∧ ¬ Pad (BitVec.ofNat 64 (h + 16)) n p) ↔
      InRange bumpW 16 p ∨ (bumpNext h n ≤ p.toNat ∧ p.toNat < heapEnd) ∨ InHdr (hs ++ [h + 8]) p := by
  have hlt := lt_bumpNext h n
  unfold bumpNext heapEnd at *
  unfold heapStart at *
  have hq : (BitVec.ofNat 64 (h + 16)).toNat = h + 16 := by rw [BitVec.toNat_ofNat]; omega
  have hq8 : (BitVec.ofNat 64 (h + 8)).toNat = h + 8 := by rw [BitVec.toNat_ofNat]; omega
  have hbw : bumpW.toNat = 0x10000000 := rfl
  unfold Pad
  rw [ho, Sym.inRange_iff (x := bumpW) (by rw [hbw]; omega), Sym.inRange_iff (x := BitVec.ofNat 64 (h + 16)) (by rw [hq]; omega), hq, hbw]
  have hsn : InHdr (hs ++ [h + 8]) p ↔ InHdr hs p ∨ (h + 8 ≤ p.toNat ∧ p.toNat < h + 16) := by
    unfold InHdr
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨a, ha | rfl, hp⟩
      · exact .inl ⟨a, ha, hp⟩
      · rw [Sym.inRange_iff (by rw [hq8]; omega), hq8] at hp
        exact .inr (by omega)
    · rintro (⟨a, ha, hp⟩ | hp)
      · exact ⟨a, .inl ha, hp⟩
      · exact ⟨h + 8, .inr rfl, by rw [Sym.inRange_iff (by rw [hq8]; omega), hq8]; omega⟩
  rw [hsn]
  by_cases hh : InHdr hs p
  · have := hh.addr hb (by omega)
    simp only [hh, or_true, true_or, true_and, iff_true]
    omega
  · simp only [hh, or_false, false_or]
    omega

/-! ## Bytes and words -/

theorem byteOf_eq (x : BitVec 64) (i : Nat) : byteOf x i = UInt8.ofNat (x.toNat / 256 ^ i) := by
  rw [byteOf, Nat.pow_mul]

/-- The 8 bytes of a value written little-endian are its word. -/
theorem wordAt_of_byteOf {d : DataMem} {a x : BitVec 64}
    (h : BytesAt d a ((List.range 8).map (byteOf x))) : WordAt d a 8 x.toNat :=
  wordAt_of_digits (by have := x.isLt; simpa using this) fun i hi => by
    have := h i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this, byteOf_eq]

/-- An environment's load of 8 bytes that hold the word `v`. -/
theorem load_of_wordAt [Kraken.Labels] {env : Env} {r off v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 8 v) :
    env.load r off 8 = BitVec.ofNat 64 v := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, ← h.2, wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- Two intervals that do not wrap and share no address are apart, the second nonempty and the
first's start apart from it even when it is empty. -/
theorem apart_of_disjoint {a b : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n')
    (hn' : 0 < n') (h : ∀ i < max n 1, ∀ j < n', a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) :
    Apart a n b n' := by
  unfold NoWrap at ha hb
  have := hb
  unfold Apart
  apply Classical.byContradiction
  intro hc
  rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
  · apply h (b.toNat - a.toNat) (by omega) 0 hn'
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · apply h 0 (by omega) (a.toNat - b.toNat) (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega

end

end ProverAsm.Runtime.LibcWitness
