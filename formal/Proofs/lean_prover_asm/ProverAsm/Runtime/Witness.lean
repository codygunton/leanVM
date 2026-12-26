module

public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Runtime.Bytes

/-!
# The contracts' hypotheses can hold, and their conclusions are not empty

Checks of `formal-statements`' section 3 on the runtime's contracts, on small concrete states:

- A runtime exists (`trivialRuntime`), and one state meets the preconditions of the memory
  functions (`memPre`), of a call into the runtime with a live block (`rtPre`, `reallocPre`) and of
  `drain` with a published job, `TOPOLOGY` and `WORKER_ID` (`drainPre`).
- The postconditions reject: a `bcmp` that reports equal strings that differ (`bcmpPost_rejects`),
  and a block handed out from the caller's memory (`handed_rejects`).

The pool's setup has its witness on a host that runs it (`LibcWitness/SetupRun.lean`). OPEN: a dispatch
that `drain`'s contract on the pool's machine rejects, as the earlier contracts had one here.
-/

namespace ProverAsm.Runtime.Witness

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **The runtime whose invariant says only where the threads' blocks (`t`) and records (`r`) are**, and what `Runtime.inv_rec` asks
of each worker, with `CURRENT` at the offset `cur` in a thread's block. -/
def trivialRuntimeAt (cur : BitVec 64) (t r : Nat → BitVec 64) : Runtime where
  budget := 0
  current := cur
  pre _ := True
  Inv σ d := σ.tls = t ∧ σ.thr = r ∧ ∀ i, 0 < i → σ.tls i ≠ 0 → ThreadRec cur σ d i
  inv_frame _ _ _ := fun ⟨h1, h2, h3⟩ he ↦ ⟨h1, h2, fun i h0 ht ↦ by
    have in8 : ∀ (a : BitVec 64) (j : Nat), j < 8 → InRange a 8 (a + BitVec.ofNat 64 j) := fun a j hj ↦ by
      unfold InRange
      bv_omega
    obtain ⟨o, v, hw, hv, hz⟩ := h3 i h0 ht
    exact ⟨o, v, hw.of_agree fun j hj ↦ he _ (o _ (in8 _ j hj)), hv, fun h ↦ ⟨(hz h).1,
      (hz h).2.of_agree fun j hj ↦ he _ ((hz h).1 _ (in8 _ j hj))⟩⟩⟩
  inv_rec _ _ := fun ⟨_, _, h⟩ ↦ h
  inv_tls _ _ _ := fun ⟨h1, h2, _⟩ ⟨h1', h2', _⟩ i _ _ ↦ ⟨by rw [h1, h1'], by rw [h2, h2']⟩

/-- The blocks of a process with one thread: the dispatcher's at `tb`, no worker. -/
def oneTls (tb : BitVec 64) (i : Nat) : BitVec 64 := if i = 0 then tb else 0

/-- `trivialRuntimeAt` with one thread, its block at `tb`. -/
abbrev oneRuntime (tb : BitVec 64) : Runtime := trivialRuntimeAt 0 (oneTls tb) fun _ ↦ 0

/-- `trivialRuntimeAt`, every block at `0`. -/
abbrev trivialRuntime : Runtime := trivialRuntimeAt 0 (fun _ ↦ 0) fun _ ↦ 0

/-- `oneRuntime`'s invariant holds of each state with one thread at `tb`. -/
theorem one_inv {tb : BitVec 64} {own : BitVec 64 → Prop} {live : List (BitVec 64 × Nat)} {arg : Nat → BitVec 64} {d : DataMem} :
    (oneRuntime tb).Inv ⟨own, live, oneTls tb, fun _ ↦ 0, arg⟩ d :=
  ⟨rfl, rfl, fun _ h0 h ↦ absurd (ite_eq_right (Nat.pos_iff_ne_zero.mp h0)) h⟩

/-- `trivialRuntime`'s invariant holds of each state that names no block. -/
theorem trivial_inv {own : BitVec 64 → Prop} {live : List (BitVec 64 × Nat)} {arg : Nat → BitVec 64} {d : DataMem} :
    trivialRuntime.Inv ⟨own, live, fun _ ↦ 0, fun _ ↦ 0, arg⟩ d :=
  ⟨rfl, rfl, fun _ _ h ↦ absurd rfl h⟩

/-- `n` bytes of `v` stored little-endian at `a`. -/
def store (d : DataMem) (a : BitVec 64) (v : Nat) (n : Nat) : DataMem :=
  writeBytes d a (fun i ↦ UInt8.ofNat (v / 256 ^ i)) n

theorem get?_store (d : DataMem) (a p : BitVec 64) (v : Nat) (n : Nat) (hn : n ≤ 2 ^ 64) :
    (store d a v n).get? p =
      if (p - a).toNat < n then some (UInt8.ofNat (v / 256 ^ (p - a).toNat)) else d.get? p :=
  get?_writeBytes d a p _ n hn

theorem get?_store_in {d : DataMem} {a p : BitVec 64} {v n : Nat} (hn : n ≤ 2 ^ 64)
    (h : (p - a).toNat < n) :
    (store d a v n).get? p = some (UInt8.ofNat (v / 256 ^ (p - a).toNat)) := by
  rw [get?_store _ _ _ _ _ hn, ite_eq_left h]

theorem get?_store_out {d : DataMem} {a p : BitVec 64} {v n : Nat} (hn : n ≤ 2 ^ 64)
    (h : ¬ (p - a).toNat < n) : (store d a v n).get? p = d.get? p := by
  rw [get?_store _ _ _ _ _ hn, ite_eq_right h]

/-- A byte is mapped after a store if the store covers it or it was mapped. -/
theorem isSome_store_iff {d : DataMem} {a p : BitVec 64} {v n : Nat} (hn : n ≤ 2 ^ 64) :
    ((store d a v n).get? p).isSome ↔ (p - a).toNat < n ∨ (d.get? p).isSome := by
  rw [get?_store _ _ _ _ _ hn]
  by_cases h : (p - a).toNat < n
  · rw [ite_eq_left h]
    exact ⟨fun _ ↦ .inl h, fun _ ↦ rfl⟩
  · rw [ite_eq_right h]
    exact ⟨.inr, fun h' ↦ h'.resolve_left h⟩

/-- Maps a byte through the stores over it. -/
macro "mapped_byte" : tactic => `(tactic| repeat (first
  | (refine (isSome_store_iff (by decide)).2 (Or.inl ?_); bv_omega)
  | refine (isSome_store_iff (by decide)).2 (Or.inr ?_)))

/-- A store holds its word. -/
theorem wordAt_store_self (d : DataMem) (a : BitVec 64) {v n : Nat} (hn : n < 2 ^ 64)
    (hv : v < 256 ^ n) : WordAt (store d a v n) a n v :=
  wordAt_of_digits hv fun i hi ↦ by
    have : (a + BitVec.ofNat 64 i - a).toNat = i := by bv_omega
    rw [get?_store_in (by omega) (by omega), this]

/-- A store elsewhere keeps a word. -/
theorem wordAt_store_other {d : DataMem} {a b : BitVec 64} {n m v w : Nat} (hm : m ≤ 2 ^ 64)
    (hab : ∀ i < n, ¬ (a + BitVec.ofNat 64 i - b).toNat < m) (h : WordAt d a n w) :
    WordAt (store d b v m) a n w := by
  have e : ∀ i < n, (store d b v m).get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) :=
    fun i hi ↦ get?_store_out hm (hab i hi)
  exact ⟨fun i hi ↦ by rw [e i hi]; exact h.1 i hi, (wordOf_congr e).trans h.2⟩

/-- Reads a word through the stores around its own. -/
macro "word_at" : tactic => `(tactic| repeat (first
  | exact wordAt_store_self _ _ (by decide) (by decide)
  | refine wordAt_store_other (by decide) (by decide) ?_))

/-- Every label at `0x3000`, `TOPOLOGY` and `POOL` there, but the runtime's GOT slots: the `j`-th
at `8 j`. -/
def labelAddr (l : Label) : Int64 :=
  if l ∈ gotLabels then Int64.ofNat (8 * gotLabels.idxOf l) else 0x3000

instance labels : Kraken.Labels := ⟨fun l ↦ some (labelAddr l)⟩

/-- No runtime function's label is a GOT slot's. -/
theorem syms_not_got : ∀ l ∈ runtimeSyms, l ∉ gotLabels := by decide

theorem label!_eq {l : Label} (h : l ∉ gotLabels) : Kraken.label! l = 0x3000 :=
  (Kraken.Labels.label!_of_label? (a := labelAddr l) rfl).trans (ite_eq_right h)

theorem addrOf_eq (l : Label) (h : l ∉ gotLabels) : addrOf l = 0x3000#64 := by
  rw [addrOf, label!_eq h]; rfl

theorem got_labels : ∀ l ∈ runtimeSyms,
    (labelAddr (gotLabel l)).toBitVec = BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) ∧
      runtimeSyms.idxOf l < 13 := by
  decide

theorem gotAddr_eq {l : Label} (h : l ∈ runtimeSyms) :
    gotAddr l = BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) := by
  rw [gotAddr, Kraken.Labels.label!_of_label? (a := labelAddr (gotLabel l)) rfl]
  exact (got_labels l h).1

/-- Byte `i` of a slot is byte `8 j + i` of the GOT. -/
theorem gotAddr_add {l : Label} (h : l ∈ runtimeSyms) (i : Nat) :
    gotAddr l + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 * runtimeSyms.idxOf l + i) := by
  have := (got_labels l h).2
  rw [gotAddr_eq h]
  bv_omega

theorem got_pairwise : runtimeSyms.Pairwise (fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8) :=
  gotPairwise_of (base := 0) fun l hl ↦ by
    have := (got_labels l hl).2
    rw [gotAddr_eq hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The GOT's 13 words, each `0x3000`. -/
def gotV : Nat := (List.range 13).foldl (fun a j ↦ a + 0x3000 * 256 ^ (8 * j)) 0

/-- The GOT: the 13 slots from `0`, each holding every label's address, `0x3000`. -/
def got : DataMem := store ∅ 0#64 gotV 104

/-- The runtime's GOT slots hold its functions where the 8 bytes at `0` hold `0x3000`, none the
runtime's. -/
theorem gotSlots_of {σ : RtState} {d : DataMem}
    (h : ∀ k < 104, d.get? (BitVec.ofNat 64 k) = some (UInt8.ofNat (0x3000 / 256 ^ (k % 8))))
    (hown : ∀ k < 104, ¬ σ.own (BitVec.ofNat 64 k))
    (hlive : ∀ b ∈ σ.live, ∀ k < 104, ¬ InRange b.1 b.2 (BitVec.ofNat 64 k)) : GotSlots σ d := by
  refine ⟨fun l hl ↦ ?_, fun b hb l hl i hi ↦ ?_, got_pairwise⟩
  · have := (got_labels l hl).2
    rw [label!_eq (syms_not_got l hl)]
    refine ⟨wordAt_of_digits (by decide) fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
    · rw [gotAddr_add hl i, h _ (by omega), show (8 * runtimeSyms.idxOf l + i) % 8 = i by omega]
      rfl
    · unfold NoWrap
      rw [gotAddr_eq hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [gotAddr_add hl i]
      exact hown _ (by omega)
  · have := (got_labels l hl).2
    rw [gotAddr_add hl i]
    exact hlive b hb _ (by omega)

theorem got_get {k : Nat} (hk : k < 104) :
    got.get? (BitVec.ofNat 64 k) = some (UInt8.ofNat (0x3000 / 256 ^ (k % 8))) := by
  have e : (BitVec.ofNat 64 k - 0#64).toNat = k := by bv_omega
  rw [got, get?_store_in (by decide) (by rw [e]; omega), e]
  have hv : ∀ k < 104, UInt8.ofNat (gotV / 256 ^ k) = UInt8.ofNat (0x3000 / 256 ^ (k % 8)) := by
    decide
  rw [hv k hk]

/-- Reads the GOT's bytes through the stores on top of it. -/
macro "got_byte" : tactic => `(tactic| (
  repeat rw [get?_store_out (by decide) (by bv_omega)]
  exact got_get (by omega)))

/-- The GOT is off a stack below `0x1100` or `0x1108`. -/
theorem gotOffStack {m : MachineData} {S : Nat} (hS : S ≤ 0x1000)
    (hr : m.regs.get64 .rsp = 0x1100#64 ∨ m.regs.get64 .rsp = 0x1108#64) :
    GotOffStack m S := fun _ hl i hi hp ↦ by
  have := (got_labels _ hl).2
  rw [gotAddr_add hl i] at hp
  change ((BitVec.ofNat 64 _) - (m.regs.get64 .rsp - BitVec.ofNat 64 S)).toNat < S + 8 at hp
  rcases hr with hr | hr <;> rw [hr] at hp <;> bv_omega

/-- The GOT and a thread's scratch as `.tdata` holds it, at `0x1800`: not borrowed, no lines (the
dangling `0x40`), its state byte `1`, its padding `0`. -/
def scratchMem : DataMem :=
  store (store (store (store (store (store got 0x1821#64 0 7) 0x1800#64 0 8) 0x1808#64 0 8)
    0x1810#64 0x40 8) 0x1818#64 0 8) 0x1820#64 1 1

/-- The memory: the GOT, two 8-byte buffers at `0x1000` (holding `1`) and `0x1008` (holding `0`),
and a stack of 152 bytes below RSP (`0x1100`) with its return address. -/
def mem : DataMem :=
  store (store (store got 0x1000#64 1 8) 0x1008#64 0 8) (0x1100#64 - 152#64) 0 160

/-- RDI and RSI point to the two buffers, RDX is `4`. -/
def m0 : MachineData where
  regs := { rsp := 0x1100, rdi := 0x1000, rsi := 0x1008, rdx := 4 }
  dmem := mem

theorem rsp0 : m0.regs.get64 .rsp = 0x1100#64 := rfl
theorem rdi0 : m0.regs.get64 .rdi = 0x1000#64 := rfl
theorem rsi0 : m0.regs.get64 .rsi = 0x1008#64 := rfl
theorem rdx0 : (m0.regs.get64 .rdx).toNat = 4 := rfl

theorem mem_stack (p : BitVec 64) (h : (p - (0x1100#64 - 152#64)).toNat < 160) :
    (mem.get? p).isSome := by
  rw [mem, get?_store_in (by decide) h]
  rfl

theorem stackOk0 {S : Nat} (hS : S ≤ 152) : StackOk m0 S := by
  refine ⟨?_, ?_, fun i hi ↦ mem_stack _ ?_⟩ <;> simp only [rspOf, rsp0] <;> bv_omega

theorem mapped0 : Mapped m0.dmem 0x1000#64 4 ∧ Mapped m0.dmem 0x1008#64 4 := by
  have h0 : WordAt mem 0x1000#64 8 1 := by unfold mem; word_at
  have h1 : WordAt mem 0x1008#64 8 0 := by unfold mem; word_at
  exact ⟨fun i hi ↦ h0.1 i (by omega), fun i hi ↦ h1.1 i (by omega)⟩

/-- The memory functions' preconditions hold together on `m0`. -/
theorem memPre : (MemcpyPre m0 ∧ StackOk m0 16) ∧ (MemsetPre m0 ∧ StackOk m0 16) ∧
    MemmovePre 16 m0 ∧ BcmpPre 16 m0 := by
  have s0 := stackOk0 (S := 0) (by decide)
  have s16 := stackOk0 (S := 16) (by decide)
  obtain ⟨h0, h1⟩ := mapped0
  simp only [MemcpyPre, MemsetPre, MemmovePre, BcmpPre, reg, rdi0, rsi0, rdx0]
  refine ⟨⟨⟨s0, h0, h1, ?_, ?_, ?_, ?_⟩, s16⟩, ⟨⟨s0, h0, ?_, ?_⟩, s16⟩, ⟨s16, h0, h1, ?_, ?_, ?_⟩,
    ⟨s16, h0, h1, ?_, ?_⟩⟩ <;>
    first | (unfold NoWrap; decide) | (unfold Apart; decide) | (unfold Apart rspOf; rw [rsp0]; decide)

/-- The runtime owns its own area, `0xA000` to `0xB000`, and nothing else: not the GOT, the pool,
the job, the stacks or the scratches. -/
def σ0 : RtState := ⟨fun p ↦ 0xA000 ≤ p.toNat ∧ p.toNat < 0xB000, [], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

theorem scratch_lt {p : BitVec 64} (hp : scratchRet m0 16 p) : p.toNat < 0x2000 := by
  change (p - (m0.regs.get64 .rsp - BitVec.ofNat 64 16)).toNat < 16 + 8 at hp
  rw [rsp0] at hp
  bv_omega

theorem gotSlots0 : GotSlots σ0 m0.dmem :=
  gotSlots_of (fun i hi ↦ by change mem.get? _ = _; rw [mem]; got_byte)
    (fun i hi ↦ by simp only [σ0]; bv_omega) fun _ h ↦ by simp [σ0] at h

/-- A call into the runtime from `m0` meets `RtPre`. -/
theorem rtPre : RtPre trivialRuntime 16 σ0 m0 :=
  ⟨stackOk0 (by decide), trivial_inv,
    ⟨fun _ h ↦ by simp [σ0] at h, .nil, fun _ h ↦ by simp [σ0] at h⟩,
    fun _ hp ↦ by have := scratch_lt hp; simp only [σ0]; omega, gotSlots0,
    gotOffStack (by decide) (.inl rsp0)⟩

/-- `realloc`'s precondition holds with the first buffer a live block, mapped. -/
theorem reallocPre :
    let σ : RtState := ⟨fun p ↦ 0x2000 ≤ p.toNat, [(0x1000#64, 4)], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
    RtPre trivialRuntime 16 σ m0 ∧ (reg m0 .rdi, 4) ∈ σ.live ∧ Mapped m0.dmem (reg m0 .rdi) 4 ∧
      NoWrap (reg m0 .rdi) 4 ∧ 0 < (reg m0 .rsi).toNat := by
  refine ⟨⟨stackOk0 (by decide), trivial_inv, ⟨?_, List.pairwise_singleton _ _, fun b hb ↦ ?_⟩,
    fun _ hp ↦ ?_, gotSlots_of (fun i hi ↦ by change mem.get? _ = _; rw [mem]; got_byte)
      (fun i hi ↦ by simp only; bv_omega) (fun b hb i hi ↦ by
        simp only [List.mem_singleton] at hb; subst hb; unfold InRange; bv_omega),
      gotOffStack (by decide) (.inl rsp0)⟩,
    by decide, mapped0.1, by unfold NoWrap; decide, by decide⟩
  · intro b hb i hi
    simp only [List.mem_singleton] at hb
    subst hb
    simp only at hi ⊢
    bv_omega
  · simp only [List.mem_singleton] at hb
    subst hb
    exact ⟨mapped0.1, by unfold NoWrap; decide, by decide⟩
  · have := scratch_lt hp
    simp only
    omega

/-- A published job: environment `0x5000`, vtable `0x6000` whose `call` slot holds `0x7000`, four
tasks. -/
def job : Job := ⟨0x5000#64, 0x6000#64, 4, 0x7000⟩

/-- The GOT, a scratch at `0x1800`, `TOPOLOGY` with one performance worker, the pool at `0x4000`
with its counter at `0` and the job published, `WORKER_ID` at `0x8000` holding `0`, and the stack
below `0x1108`. -/
def poolMem : DataMem :=
  store (store (store (store (store (store (store (store (store (store scratchMem
    0x3000#64 1 8) 0x3008#64 0 8) 0x3010#64 0 4) 0x4080#64 0 8) 0x4200#64 0x5000 8)
    0x4208#64 0x6000 8) 0x4210#64 4 8) 0x6028#64 0x7000 8) 0x8000#64 0 8)
    (0x1108#64 - 152#64) 0 160

def m1 : MachineData where
  regs := { rsp := 0x1108, rdi := 0x4000 }
  dmem := poolMem

theorem rdi1 : m1.regs.get64 .rdi = 0x4000#64 := rfl

theorem rsp1 : m1.regs.get64 .rsp = 0x1108#64 := rfl

theorem poolMem_stack (p : BitVec 64) (h : (p - (0x1108#64 - 152#64)).toNat < 160) :
    (poolMem.get? p).isSome := by
  rw [poolMem, get?_store_in (by decide) h]
  rfl

theorem stackOk1 : StackOk m1 144 := by
  refine ⟨?_, ?_, fun i hi ↦ poolMem_stack _ ?_⟩ <;> simp only [rspOf, rsp1] <;> bv_omega

/-- `drain`'s precondition holds, with a stack and return address apart from the job's environment word. -/
theorem drainPre : DrainPre 16 1 job 0x8000#64 0 0 m1 ∧ Mapped m1.dmem 0x4200#64 8 ∧
    ∀ p, scratchRet m1 (16 + drainFrame) p → ¬ InRange 0x4200#64 8 p := by
  refine ⟨?_, ?_, fun p hp ↦ ?_⟩
  · refine ⟨stackOk1, by simp only [rspOf, rsp1]; decide, ⟨1, 0, ?_, ?_, ?_, rfl, by decide⟩, by unfold NoWrap; decide, ?_,
      ⟨by decide, ?_, ?_, ?_, ?_, by unfold NoWrap; decide⟩, ?_, by decide, rfl⟩ <;>
      (try simp (disch := decide) only [addrOf_eq, reg, rdi1, job, poolCounter, poolJob, vtableCall]) <;>
      (change WordAt poolMem _ _ _; unfold poolMem; word_at)
  · have h : WordAt poolMem 0x4200#64 8 0x5000 := by unfold poolMem; word_at
    exact h.1
  · simp only [scratchRet, InRange, rspOf, rsp1, drainFrame] at hp ⊢
    bv_omega

/-- `bcmp` rejects a return of `0` on two strings that differ. -/
theorem bcmpPost_rejects : ¬ BcmpPost 16 m0 { m0 with regs := { rax := 0 } } := by
  intro ⟨h, _⟩
  have e := congrArg List.head? (h.mp (by decide))
  simp only [bytesOf, reg, show (m0.regs.get64 .rdx).toNat = 0 + 1 + 3 from rfl,
    List.range_succ_eq_map, List.map_cons, List.head?_cons] at e
  change some ((mem.get? _).getD 0) = some ((mem.get? _).getD 0) at e
  rw [mem, get?_store_out, get?_store_out, get?_store_in, get?_store_out, get?_store_in] at e
  · revert e
    decide
  all_goals decide

/-- A block handed out never holds the caller's memory: the runtime does not own the first buffer,
which is mapped. -/
theorem handed_rejects : ¬ Handed 16 σ0 σ0 (fun _ ↦ False) m0 m0 0x1000#64 4 := by
  intro ⟨_, _, h⟩
  rcases (h 0 (by decide)).1 with h | h | h
  · simp [σ0] at h
  · change (mem.get? _).isNone at h
    rw [mem, get?_store_out, get?_store_out, get?_store_in] at h
    · revert h
      decide
    all_goals decide
  · exact h

end

end ProverAsm.Runtime.Witness
