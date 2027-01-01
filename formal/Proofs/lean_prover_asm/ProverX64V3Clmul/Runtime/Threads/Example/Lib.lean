import ProverX64V3Clmul.Runtime.Threads.Example.Walks

/-!
# The example's layout, memory and C library

- the pool's layout `L` (two threads: thread 0 and worker 1), the runtime `rt` (64 bytes of stack for a library call);
- `fill`: bytes made data memory; the first memory `mem0`: thread 0's stack, the block that `malloc` hands out (the
  library's), worker 1's record;
- `C`: the library of the contracts' witness (`Start/Witness.lean`: `malloc` hands out `mallocAt`, `free` frees), as
  one `LibCalls`, its state `G` and live blocks `blk`; `g0`, the library's first state, owning the block;
- `call_heap`, `wr_heap`: at the allocator's entries a call is its contract (`AllocCallIn`); `call_stop`: at the stop
  places there is no call;
- which bytes are thread 0's (`mine_stack`, `mine_errno`, `mine_block`) and which are idle (`idle_rec`).
-/

namespace ProverAsm.Threads.Example

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Threads.Start

attribute [local instance] exHost

/-! ## The layout -/

/-- The pool's layout: the pool at `0x700000`, the workers' array at `0x710000`, two threads; thread `i`'s
thread-local block at `0x500000 + 0x1000 i` (256 bytes), its stack at `0x400000 + 0x10000 i` (64 KiB), its record at
`0x600000 + 0x100 i`, its thread pointer at `0x800000 + 0x1000 i`; the `errno` word `0x200` after the block; no
statics written by the idle pool. -/
def L : PoolLayout where
  p := 0x700000
  wp := 0x710000
  T := 2
  tls i := (0x500000#64 + 0x1000#64 * BitVec.ofNat 64 i, 0x100)
  stack i := (0x400000#64 + 0x10000#64 * BitVec.ofNat 64 i, 0x10000)
  record i := 0x600000#64 + 0x100#64 * BitVec.ofNat 64 i
  tp i := 0x800000#64 + 0x1000#64 * BitVec.ofNat 64 i
  errnoOff := 0x200
  statics _ := False

/-- Thread 0's thread pointer (its block of thread-local storage). -/
def tb0 : BitVec 64 := 0x500000
/-- Worker 1's. -/
def tb1 : BitVec 64 := 0x501000
/-- Worker 1's record. -/
def rec1 : BitVec 64 := 0x600100
/-- Thread 0's RSP at the start. -/
def R0 : BitVec 64 := 0x408000
/-- The size that thread 0 asks of `malloc`, and the address the witness hands out: RDI is both. -/
def N : Nat := 0x10000

theorem tls0 : L.tls 0 = (tb0, 0x100) := by simp [L, tb0]
theorem tls1 : L.tls 1 = (tb1, 0x100) := by simp [L, tb1]
theorem mallocAt_eq : mallocAt = BitVec.ofNat 64 N := rfl

/-- The example's runtime: 64 bytes of stack for a library call; its invariant is never used. -/
def rt : Runtime where
  budget := 64
  current := 0
  pre _ := True
  Inv _ _ := False
  inv_frame _ _ _ h _ := h
  inv_rec _ _ h := h.elim
  inv_tls _ _ _ h := h.elim

/-- The `errno` offset of the library's calls: the layout's. -/
def off : BitVec 64 := 0x200

/-! ## Memory -/

/-- The `n` bytes at `a` made data memory, holding `0`. -/
@[irreducible] def fill (m : DataMem) (a : BitVec 64) (n : Nat) : DataMem :=
  (List.range n).foldl (fun m i ↦ m.insert (a + BitVec.ofNat 64 i) 0) m

theorem get?_fill (m : DataMem) (a : BitVec 64) (q : BitVec 64) :
    ∀ n, n < 2 ^ 64 → (fill m a n).get? q = if (q - a).toNat < n then some 0 else m.get? q
  | 0, _ => by simp [fill]
  | n + 1, hn => by
    have ih := get?_fill m a q n (by omega)
    have e : fill m a (n + 1) = (fill m a n).insert (a + BitVec.ofNat 64 n) 0 := by
      simp only [fill, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [e, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, ← Std.ExtHashMap.get?_eq_getElem?, ih]
    by_cases hq : q = a + BitVec.ofNat 64 n
    · subst hq
      have : (a + BitVec.ofNat 64 n - a).toNat = n := by
        rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [this]
      simp
    · have hb : ¬ (a + BitVec.ofNat 64 n == q) = true := by simpa using Ne.symm hq
      rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
      have : (q - a).toNat ≠ n := fun h ↦ hq (by
        have h' : BitVec.ofNat 64 (q - a).toNat = BitVec.ofNat 64 n := by rw [h]
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h'
        rw [← h']; simp)
      split_ifs <;> first | rfl | omega

theorem mem0_exists : ∃ d : DataMem, ∀ q, d.get? q =
    if (q - rec1).toNat < 8 then some 0 else if (q - mallocAt).toNat < N then some 0 else
      if (q - 0x407f00#64).toNat < 256 then some 0 else none :=
  ⟨fill (fill (fill ∅ 0x407f00 256) mallocAt N) rec1 8, fun q ↦ by
    rw [get?_fill _ _ _ _ (by decide), get?_fill _ _ _ _ (by decide), get?_fill _ _ _ _ (by decide)]
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]
    rfl⟩

/-- The first memory: 256 bytes of thread 0's stack below `R0`, the block at `mallocAt`, worker 1's record. It is
taken as a memory with these bytes (`mem0_exists`, by `fill`), so that no check unfolds its 65536 bytes. -/
noncomputable def mem0 : DataMem := Classical.choose mem0_exists

theorem get?_mem0 (q : BitVec 64) : mem0.get? q =
    if (q - rec1).toNat < 8 then some 0 else if (q - mallocAt).toNat < N then some 0 else
      if (q - 0x407f00#64).toNat < 256 then some 0 else none :=
  Classical.choose_spec mem0_exists q

/-- A whole word stored keeps every byte data memory. -/
theorem isSome_storeInt {d : DataMem} {a q : BitVec 64} {v : Int} (h : (d.get? q).isSome) :
    ((Mem.storeInt d a 8 v).get? q).isSome := by
  rw [Sym.get?_storeInt _ _ _ _ _ (Nat.le_refl _)]
  split
  · rename_i hl
    rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hl)]
    rfl
  · exact h

theorem mapped_storeInt {d : DataMem} {a b : BitVec 64} {n : Nat} {v : Int} (h : Mapped d b n) :
    Mapped (Mem.storeInt d a 8 v) b n := fun i hi ↦ isSome_storeInt (h i hi)

/-- The bytes a whole word's store changes are its own. -/
theorem get?_storeInt_out {d : DataMem} {a q : BitVec 64} {v : Int} (h : ¬ InRange a 8 q) :
    (Mem.storeInt d a 8 v).get? q = d.get? q := by
  rw [Sym.get?_storeInt _ _ _ _ _ (Nat.le_refl _)]
  simp only [show ¬ (q - a).toNat < 8 from h, ite_false]

/-! ## The library -/

/-- The threads' own bytes, as the witness's library states them: none beyond the image. -/
abbrev Th0 : BitVec 64 → Prop := fun _ ↦ False

/-- The library's state. -/
abbrev G := WLib Th0

/-- **The example's library**: the contracts' witness (`sCall`: the allocator's contract, `malloc` handing out
`mallocAt` when it can), always in order. -/
noncomputable def C : LibCalls G where
  call := sCall glibcAlloc rt exLib off
  rd _ := sRd glibcAlloc rt
  wr tb := sWr glibcAlloc rt off tb
  own := WLib.O
  ok _ := True
  ok_keep tb g st _ h := s_mono glibcAlloc rt exLib off tb g st (fun _ _ hs ↦ ⟨hs, fun _ ↦ trivial⟩) h
  mono tb g st _ _ hPQ h := s_mono glibcAlloc rt exLib off tb g st hPQ h
  frame := s_frame glibcAlloc rt exLib off
  agree := s_agree glibcAlloc rt exLib off
  fenced _ _ _ := true

/-- Its live blocks. -/
def blk (g : G) : BitVec 64 → Nat → Prop := g.B

/-- No thread spawns in the example. -/
def Sp : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop :=
  fun _ _ _ _ _ _ ↦ False

/-- The library's first state: no live block, the `N` bytes at `mallocAt` its own. -/
def g0 : G where
  B _ _ := False
  K _ := False
  O q := InRange mallocAt N q
  uniq _ _ _ h := h.elim
  bhole _ _ h := h.elim
  ohole q h := ⟨fun hh ↦ by unfold InRange InHole at *; rw [mallocAt_eq] at h; unfold N at h; bv_omega, id⟩
  disj _ _ _ _ h := h.elim
  bo _ _ h := h.elim

/-- At an entry of the allocator a call is its contract. -/
theorem call_heap {tb : BitVec 64} {g : G} {st : MachineState} (hs : HeapPc glibcAlloc st.pc)
    (P : G → MachineState → Prop) :
    C.call tb g st P ↔ AllocCallIn rt glibcAlloc C0 off tb WLib.B WLib.K g st P := by
  have hn : ¬ (StartPc st.pc ∧ ¬ MemPc st.pc) := fun h ↦ heap_not_start startApart hs h.1
  have hs' : HeapPc glibcAlloc st.pc ∧ ¬ MemPc st.pc := ⟨hs, not_mem_of startApart (heap_mem hs)⟩
  show sCall glibcAlloc rt exLib off tb g st P ↔ _
  simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hn), ite_eq_left_of_eq_true _ _ (eq_true hs')]

/-- At an entry of the allocator its writes are the contract's. -/
theorem wr_heap {tb : BitVec 64} {g : G} {st : MachineState} (hs : HeapPc glibcAlloc st.pc) :
    C.wr tb g st = libWr rt (heapW glibcAlloc WLib.B g (tb + off) st.pc) st.data := by
  have hn : ¬ (StartPc st.pc ∧ ¬ MemPc st.pc) := fun h ↦ heap_not_start startApart hs h.1
  have hs' : HeapPc glibcAlloc st.pc ∧ ¬ MemPc st.pc := ⟨hs, not_mem_of startApart (heap_mem hs)⟩
  funext q
  show sWr glibcAlloc rt off tb g st q = _
  simp only [sWr, ite_eq_right_of_eq_false _ _ (eq_false hn), ite_eq_left_of_eq_true _ _ (eq_true hs')]

theorem malloc_heap : HeapPc glibcAlloc (Kraken.label! "malloc") := .inl (.inl rfl)
theorem free_heap : HeapPc glibcAlloc (Kraken.label! "free") := .inr rfl

theorem startPc_of {pc : Int64} (h : StartPc pc) :
    pc ∈ ([0x100006, 0x100007, 0x100008, 0x100009, 0x10000a, 0x10000b] : List Nat).map A := by
  obtain ⟨l, hl, rfl⟩ := h
  simp only [startLabels, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [l_atexit, l_self, l_setname, l_setspecific, l_keydelete, l_keycreate]

/-- **At a stop place the library has no call**: a thread there cannot step. -/
theorem call_stop {tb : BitVec 64} {g : G} {st : MachineState} {P : G → MachineState → Prop} {n : Nat}
    (hn : n = 0x10001e ∨ n = 0x100023) (hp : st.pc = A n) : ¬ C.call tb g st P := by
  intro hc
  change sCall glibcAlloc rt exLib off tb g st P at hc
  have hb : n < 0x200000 := by omega
  have ne : ∀ m ∈ ([0x100000, 0x100001, 0x100002, 0x100003, 0x100004, 0x100005, 0x100006, 0x100007, 0x100008,
      0x100009, 0x10000a, 0x10000b, 0x10000c, 0x10000d, 0x10000e, 0x10000f, 0x100010, 0x100011] : List Nat),
      st.pc ≠ A m := fun m hm e ↦ by
    rw [hp] at e
    have := A_inj (Nat.lt_trans hb (by decide)) (small (by decide) m hm) e
    have key : ∀ m ∈ ([0x100000, 0x100001, 0x100002, 0x100003, 0x100004, 0x100005, 0x100006, 0x100007, 0x100008,
        0x100009, 0x10000a, 0x10000b, 0x10000c, 0x10000d, 0x10000e, 0x10000f, 0x100010, 0x100011] : List Nat),
        m ≠ 0x10001e ∧ m ≠ 0x100023 := by decide
    have := key m hm
    omega
  have hS : ¬ StartPc st.pc := fun h' ↦ by
    obtain ⟨m, hm, e⟩ := List.mem_map.1 (startPc_of h')
    exact ne m (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; omega) e.symm
  have hH : ¬ HeapPc glibcAlloc st.pc := by
    rintro ((e | e | e | e) | e)
    · exact ne _ (by simp) (e.trans l_malloc)
    · exact ne _ (by simp) (e.trans l_calloc)
    · exact ne _ (by simp) (e.trans l_realloc)
    · exact ne _ (by simp) (e.trans l_memalign)
    · exact ne _ (by simp) (e.trans l_free)
  have hE : ¬ st.pc = Kraken.label! "__errno_location" := fun e ↦ ne _ (by simp) (e.trans l_errno)
  have hF : ¬ (WakeAt st ∨ WaitAt st) := by
    rintro (h | h) <;> exact ne 0x100005 (by simp) (h.1.trans l_syscall)
  have hM : ¬ MemPc st.pc := by
    rintro (e | e | e | e)
    · exact ne _ (by simp) (e.trans l_memcpy)
    · exact ne _ (by simp) (e.trans l_memmove)
    · exact ne _ (by simp) (e.trans l_memset)
    · exact ne _ (by simp) (e.trans l_bcmp)
  simp only [sCall, hS, hH, hE, hF, hM, false_and, ite_false, Site.wCall] at hc
  exact ne 0x100004 (by simp) (hc.1.trans l_tls)

/-! ## Thread 0's bytes and the idle ones -/

theorem not_idle {q : BitVec 64} (h : IdleBytes L q) :
    (q - 0x700000#64).toNat < 8 ∨ (q - 0x700100#64).toNat < 8 ∨ (q - 0x710000#64).toNat < 48 ∨
      (q - rec1).toNat < 48 ∨ (q - tb1).toNat < 0x100 ∨ (q - (tb1 + 0x200#64)).toNat < 4 ∨
      (q - 0x410000#64).toNat < 0x10000 := by
  rcases h with h | h | h | ⟨i, h0, h2, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · obtain rfl : i = 1 := by simp only [L] at h2; omega
    rcases h with h | h | h | h
    · exact .inr (.inr (.inr (.inl h)))
    · rw [tls1] at h; exact .inr (.inr (.inr (.inr (.inl h))))
    · rw [tls1] at h; exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))

/-- **Thread 0's bytes** in `[lo, hi)`, the range of its stack, thread-locals or `errno` word: none idle, none its
`rseq` area's, none a static. -/
theorem mine_of {H : List (BitVec 64 × Nat)} {q : BitVec 64} (hin : InRange (L.stack 0).1 (L.stack 0).2 q ∨
    InRange (L.tls 0).1 (L.tls 0).2 q ∨ InRange ((L.tls 0).1 + L.errnoOff) 4 q ∨ HostImage q ∨
      ∃ b ∈ H, InRange b.1 b.2 q)
    (hlo : 0x400000 ≤ q.toNat ∧ q.toNat < 0x410000 ∨ 0x500000 ≤ q.toNat ∧ q.toNat < 0x500204 ∨
      0x10000 ≤ q.toNat ∧ q.toNat < 0x20000 ∨ 0x100000 ≤ q.toNat ∧ q.toNat < 0x100024) :
    Mine L H q := by
  refine ⟨hin, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ h⟩
  · unfold Rseq InRange at h
    simp only [L] at h
    bv_omega
  · have := not_idle h
    unfold rec1 tb1 at this
    bv_omega

theorem mine_stack {H : List (BitVec 64 × Nat)} {q : BitVec 64} (h : 0x400000 ≤ q.toNat ∧ q.toNat < 0x410000) :
    Mine L H q :=
  mine_of (.inl (by unfold InRange; simp only [L]; bv_omega)) (.inl h)

theorem mine_errno {H : List (BitVec 64 × Nat)} {q : BitVec 64} (h : InRange (tb0 + off) 4 q) : Mine L H q :=
  mine_of (.inr (.inr (.inl (by rw [tls0]; exact h)))) (.inr (.inl (by unfold InRange tb0 off at h; bv_omega)))

theorem mine_block {H : List (BitVec 64 × Nat)} (hH : (mallocAt, N) ∈ H) {q : BitVec 64} (h : InRange mallocAt N q) :
    Mine L H q :=
  mine_of (.inr (.inr (.inr (.inr ⟨_, hH, h⟩)))) (.inr (.inr (.inl (by
    unfold InRange at h; rw [mallocAt_eq] at h; unfold N at h; bv_omega))))

/-- A byte of thread 0's is no idle one, nor a static the idle pool writes. -/
theorem mine_not_idleW {H : List (BitVec 64 × Nat)} {q : BitVec 64} (h : Mine L H q) : ¬ IdleW L q :=
  fun hw ↦ hw.elim h.2.2.1 h.2.2.2

theorem idle_rec {q : BitVec 64} (h : InRange rec1 8 q) : IdleBytes L q :=
  .inr (.inr (.inr ⟨1, by decide, by decide, .inl (by
    unfold InRange at h ⊢; simp only [L, rec1] at h ⊢; unfold threadBytes; bv_omega)⟩))

theorem rec_not_mine {H : List (BitVec 64 × Nat)} {q : BitVec 64} (h : InRange rec1 8 q) : ¬ Mine L H q :=
  fun hm ↦ hm.2.2.1 (idle_rec h)

end ProverAsm.Threads.Example
