module

public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Runtime.X64.AllocStop
public import ProverAsm.Runtime.Mono
public import ProverAsm.Runtime.X64.CallRule

/-!
# Allocations with room in the heap

`malloc`'s contract lets each call fail. So a contract over it gives a stop as one of its ends, and does not say that
the other end is reached. Here a runtime's invariant can say how much room the heap has, and an allocation goes from one
runtime to one with less room:

- `MallocTo rt rt' Full S n`: `malloc` of `n` bytes from `rt` to `rt'`. It fails only if `Full` holds.
- `Rooms R Full S`: `R r` is a runtime with room for `r` bytes. An allocation of `n` bytes takes `blockRoom n` of them.
  With `Full` false, no allocation with room fails. `Rooms.const`: each runtime with the C library's contracts, with
  `Full` true, so that the contracts with stops are instances.
- `NewSpecAt`: `MerkleBuilder::new`'s contract from `rt` to `rt'`. Its stops are exact: a failed allocation
(`AllocStop`) if `Full` holds, or an assertion that its arguments do not meet (`NewArgs`). Its return is
`NewPostAligned`; `NewSpecAt.spec` gives `NewSpec`.
-/

namespace ProverAsm.Contract.Commit.Room

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-- `rt'`'s invariant is weaker than `rt`'s. -/
def Weaker (rt rt' : Runtime) : Prop := ∀ σ d, rt.Inv σ d → rt'.Inv σ d

/-- The room that an allocation of `n` bytes takes: the block, its header and the padding. -/
def blockRoom (n : Nat) : Nat := n + 32

/-- `new`'s assertions on its arguments: the leaves a power of two of at most `2^61`; a row of at least the data and at
most the leaf; the hashed image in the staging tile (`16384` bytes). -/
def NewArgs (nl rw dw lw : Nat) : Prop :=
  (∃ kk, nl = 2 ^ kk ∧ kk ≤ 61) ∧ (1 ≤ dw ∧ dw ≤ rw ∧ rw ≤ lw) ∧ 8 * lw - 136 * ((8 * lw - 8 * dw) / 136) ≤ 16384

section
variable [Kraken.Labels]

/-- **Why `new` stops**: a failed allocation, or arguments that do not meet its assertions. -/
def NewStop (Full : Prop) (nl rw dw lw : Nat) (st : MachineState) : Prop :=
  (Full ∧ AllocStop st) ∨ ¬ NewArgs nl rw dw lw

end

section
variable [Host]

/-- **`malloc` of `n` bytes from `rt` to `rt'`**, failing only if `Full` holds. -/
def MallocTo (rt rt' : Runtime) (Full : Prop) (S n : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "malloc") (fun m ↦ RtPre rt S σ m ∧ (reg m .rdi).toNat = n ∧ m.df = false)
    fun m m' ↦ ((∃ σ', Allocated rt' S σ σ' m m' (reg m' .rax) n (MallocAligned n)) ∧ (reg m' .rax = 0 → Full)) ∧
      m'.df = false

/-- **`calloc` of `n` bytes from `rt` to `rt'`**, failing only if `Full` holds. -/
def CallocTo (rt rt' : Runtime) (Full : Prop) (S n : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "calloc")
    (fun m ↦ RtPre rt S σ m ∧ (reg m .rdi).toNat * (reg m .rsi).toNat = n ∧ m.df = false)
    fun m m' ↦ ((∃ σ', Allocated rt' S σ σ' m m' (reg m' .rax) n (MallocAligned n) ∧
      (reg m' .rax ≠ 0 → n < 2 ^ 64 ∧ BytesAt m'.dmem (reg m' .rax) (List.replicate n 0))) ∧
        (reg m' .rax = 0 → Full)) ∧ m'.df = false

/-- **The runtimes `R r` with room for `r` bytes**: an allocation of `n` bytes takes `blockRoom n` of the room, and
fails only if `Full` holds. -/
structure Rooms (R : Nat → Runtime) (Full : Prop) (S : Nat) : Prop where
  weak : ∀ {a b}, a ≤ b → Weaker (R b) (R a)
  malloc : ∀ n a, 0 < n → MallocTo (R (blockRoom n + a)) (R a) Full S n
  calloc : ∀ n a, 0 < n → CallocTo (R (blockRoom n + a)) (R a) Full S n

/-- **`new`'s contract from `rt` to `rt'`**, for `nl` leaves, with its exact stops. -/
def NewSpecAt (rt rt' : Runtime) (Full : Prop) (S lanes nl : Nat) : Prop :=
  ∀ σ rw dw lw, SpecOrStopIn (NewStop Full nl rw dw lw) (Kraken.label! newLabel) (NewPre rt S σ nl rw dw lw)
    (NewPostAligned rt' S σ lanes nl rw dw lw)

end

end

public section

theorem Weaker.rfl {rt : Runtime} : Weaker rt rt := fun _ _ h ↦ h

/-- The weaker runtime has no more fixed bytes. -/
theorem Weaker.fixes {rt rt' : Runtime} (hw : Weaker rt rt') {p : BitVec 64} {b : Option UInt8} (h : rt'.Fixes p b) : rt.Fixes p b :=
  fun σ d hi ↦ h σ d (hw σ d hi)

theorem _root_.ProverAsm.Runtime.MemcpySpec.weak [Host] {rt rt' : Runtime} (hw : Weaker rt rt') {S : Nat} (h : MemcpySpec rt' S) : MemcpySpec rt S :=
  Spec.weaken h (fun _ ⟨a, b, c⟩ ↦ ⟨a, b, c.weaken fun _ _ ↦ hw.fixes⟩) fun _ _ _ h ↦ h

theorem _root_.ProverAsm.Runtime.MemsetSpec.weak [Host] {rt rt' : Runtime} (hw : Weaker rt rt') {S : Nat} (h : MemsetSpec rt' S) : MemsetSpec rt S :=
  Spec.weaken h (fun _ ⟨a, b, c⟩ ↦ ⟨a, b, c.weaken fun _ _ ↦ hw.fixes⟩) fun _ _ _ h ↦ h

theorem _root_.ProverAsm.Runtime.RtPre.weak [Kraken.Labels] {rt rt' : Runtime} (hw : Weaker rt rt') {S : Nat}
    {σ : RtState} {m : MachineData}
    (h : RtPre rt S σ m) : RtPre rt' S σ m := ⟨h.1, hw _ _ h.2.1, h.2.2⟩

theorem _root_.ProverAsm.Contract.Commit.Merkle.NewPre.weak [Kraken.Labels] {rt rt' : Runtime} (hw : Weaker rt rt')
    {S : Nat} {σ : RtState}
    {nl rw dw lw : Nat} {m : MachineData} (h : NewPre rt S σ nl rw dw lw m) : NewPre rt' S σ nl rw dw lw m :=
  ⟨RtPre.weak hw h.1, h.2⟩

section
variable [Host] {rt : Runtime} {S : Nat}

theorem mallocTo_of (h : MallocSpec rt S) {n : Nat} (hn : 0 < n) : MallocTo rt rt True S n := fun σ m ⟨h1, h2, h3⟩ ↦
  (h σ m ⟨h1, by omega, h3⟩).mono fun _ ⟨p1, p2, ⟨σ', hal⟩, p3⟩ ↦ ⟨p1, p2, ⟨⟨σ', h2 ▸ hal⟩, fun _ ↦ trivial⟩, p3⟩

theorem MallocTo.up {rt' : Runtime} {F : Prop} {n S' : Nat} (h : MallocTo rt rt' F S n) (hle : S ≤ S') :
    MallocTo rt rt' F S' n := fun σ ↦
  Spec.weaken (h σ) (fun _ ⟨a, r⟩ ↦ ⟨RtPre.down hle a, r⟩)
    fun _ _ hm ⟨⟨⟨σ', al⟩, z⟩, d⟩ ↦ ⟨⟨⟨σ', RtPost.up hm.1.1 hle al.1, al.2.1.imp id fun ⟨a, b, c, e⟩ ↦
      ⟨a, Handed.up hm.1 (fun _ h ↦ h.elim) b, c, e⟩, al.2.2⟩, z⟩, d⟩

/-- A start with more room. -/
theorem MallocTo.of_weak {rt1 rt' : Runtime} {F : Prop} {n : Nat} (h : MallocTo rt rt' F S n) (hw : Weaker rt1 rt) :
    MallocTo rt1 rt' F S n := fun σ m hm ↦
  (h σ m ⟨RtPre.weak hw hm.1, hm.2⟩)

theorem callocTo_of (h : CallocSpec rt S) {n : Nat} (hn : 0 < n) : CallocTo rt rt True S n := fun σ m ⟨h1, h2, h3⟩ ↦
  (h σ m ⟨h1, by omega, h3⟩).mono fun _ ⟨p1, p2, ⟨σ', hal⟩, p3⟩ ↦ ⟨p1, p2, ⟨⟨σ', h2 ▸ hal⟩, fun _ ↦ trivial⟩, p3⟩

/-- **Each runtime with the C library's contracts**, whose allocations can always fail. -/
theorem Rooms.const (hm : MallocSpec rt S) (hc : CallocSpec rt S) : Rooms (fun _ ↦ rt) True S :=
  ⟨fun _ ↦ Weaker.rfl, fun _ _ hn ↦ mallocTo_of hm hn, fun _ _ hn ↦ callocTo_of hc hn⟩

theorem NewSpecAt.spec {lanes : Nat} (h : ∀ nl, NewSpecAt rt rt True S lanes nl) : NewSpec rt S lanes :=
  fun σ nl rw dw lw m hm ↦ (h nl σ rw dw lw m hm).mono fun _ ↦
    Or.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.post⟩) And.left

end

end

end ProverAsm.Contract.Commit.Room
