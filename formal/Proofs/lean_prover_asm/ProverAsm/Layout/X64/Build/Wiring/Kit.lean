module

public import ProverAsm.Runtime.X64.HeapTrack
public import ProverAsm.Runtime.X64.AllocStop
public import ProverAsm.Runtime.Hole
public import ProverAsm.Runtime.Fragment
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverAsm.Statement.Runtime
public import Bridge.ProverAsm.Statement.Build.X64

/-!
# The bus's wiring in `cpu::prove_execution`: a cut with the run's heap

The code from 4234 to the call of `prove_balance` (4853) calls `malloc`, `memcpy`, `free` and `__rust_alloc`, and no
dispatch. Two parts describe a state `d` of it, against the state `m0` at 4234:

- `AtC`: the machine is at a cut (`At2`): its registers, the words that the cut knows, its regions. The cut says
  nothing of the other memory;
- `Run`: the heap (`Heap`): the blocks of `m0` that the code took back (`old`), those that it holds (`new`) with byte
  strings in them (`txt`). All other writes are in the frame and the callees' stack (`Stk`). The hole is left alone.

`Run.leaf` and `edge` take both across a walk, `Run.malloc`, `Run.free`, `Run.take`, `Run.copy` and `callC` across a
call. Every cut has the same first eight regions (`rsS`): the frame with the callees' return slot, three GOT slots, the
first columns of the tables, and the three constants of the spans.

`StartOk` is the premise. Writer: the loop over the tables (3748 to 4234), from the runtime's facts at 3748
(`OpenKeeps`, `ReadyAt.image`).
-/

namespace ProverAsm.Layout.X64.Wiring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Runtime.Fragment (fragBase)
open ProverAsm.Statement.Build.X64 (globalColumnBasesLabel)

@[expose] public section

/-! ## The static regions -/

/-- The read-only data that the code reads: the tables' first columns, and the spans' three constants. -/
def rodT : List (Label × Nat) :=
  [(globalColumnBasesLabel, 48), (".LCPI325_5", 32), (".LCPI325_6", 32), (".LCPI325_7", 32)]

/-- The label regions, in the order of the cuts' regions 1 to 7. -/
def labT : List (Label × Nat) :=
  [(gotLabel "malloc", 8), (gotLabel "free", 8), (gotLabel "memcpy", 8)] ++ rodT

/-- The static regions of every cut: the frame (ghost 17), then `labT`. -/
def rsS : List (Nat × Nat) := [(17, 2896), (18, 8), (19, 8), (20, 8), (21, 48), (22, 32), (23, 32), (24, 32)]

/-- Their labels. -/
def labS : List (Label × Nat) :=
  [(gotLabel "malloc", 1), (gotLabel "free", 2), (gotLabel "memcpy", 3), (globalColumnBasesLabel, 4),
    (".LCPI325_5", 5), (".LCPI325_6", 6), (".LCPI325_7", 7)]

/-- Their words. -/
def wordS : List Write :=
  [⟨1, 0, 8, .label "malloc"⟩, ⟨2, 0, 8, .label "free"⟩, ⟨3, 0, 8, .label "memcpy"⟩, ⟨4, 0, 8, .lit 6⟩,
    ⟨4, 8, 8, .lit 21⟩, ⟨4, 16, 8, .lit 36⟩, ⟨4, 24, 8, .lit 44⟩, ⟨4, 32, 8, .lit 59⟩, ⟨4, 40, 8, .lit 73⟩,
    ⟨5, 0, 8, .lit 6⟩, ⟨5, 8, 8, .lit 15⟩, ⟨5, 16, 8, .lit 21⟩, ⟨5, 24, 8, .lit 15⟩, ⟨6, 0, 8, .lit 36⟩,
    ⟨6, 8, 8, .lit 8⟩, ⟨6, 16, 8, .lit 44⟩, ⟨6, 24, 8, .lit 15⟩, ⟨7, 0, 8, .lit 59⟩, ⟨7, 8, 8, .lit 14⟩,
    ⟨7, 16, 8, .lit 73⟩, ⟨7, 24, 8, .lit 137⟩]

/-- The read-only regions among them. -/
def roS : List Nat := [1, 2, 3, 4, 5, 6, 7]

/-- A cut at `i` with the static regions and `rs` after them. -/
def cut (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) (rs : List (Nat × Nat) := [])
    (ro : List Nat := []) (bounds : List (Sym × Nat) := []) : Cut2 where
  i := i
  rs := rsS ++ rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := words ++ wordS
  bounds := bounds
  labels := labS
  ro := roS ++ ro
  born := List.range (8 + rs.length)
  ret := ret

/-! ## The premise and the run -/

/-- A byte of the frame's 2888 bytes or of the `S` bytes below it. -/
def Frm (S : Nat) (m0 : MachineData) (q : BitVec 64) : Prop :=
  (rspOf m0).toNat ≤ q.toNat + S ∧ q.toNat < (rspOf m0).toNat + 2888

/-- The ranges of the frame that the code from 4234 to 4853 writes: the call's eight stack arguments, its own slots, and
the owner lists at `480`, `1264` and `1344`. -/
def dirtR : List (Nat × Nat) :=
  [(0, 64), (80, 88), (96, 128), (144, 152), (160, 168), (192, 200), (480, 544), (1264, 1336), (1344, 1416)]

/-- **A byte that the code may write by its stack pointer**: below the frame, or in `dirtR`. So the rest of the frame is
as at the start (`Run.far_same`). -/
def Stk (S : Nat) (m0 : MachineData) (q : BitVec 64) : Prop :=
  Frm S m0 q ∧ (q.toNat < (rspOf m0).toNat ∨ ∃ r ∈ dirtR, (rspOf m0).toNat + r.1 ≤ q.toNat ∧
    q.toNat < (rspOf m0).toNat + r.2)

/-- A byte of data memory that is neither the runtime's nor a live block's at the start. -/
def Far (σ0 : RtState) (m0 : MachineData) (q : BitVec 64) : Prop :=
  (m0.dmem.get? q).isSome ∧ ¬σ0.own q ∧ ∀ b ∈ σ0.live, ¬InRange b.1 b.2 q

/-- **What the run asks of its start** `m0`, with the runtime at `σ0` and `S` bytes of stack below the frame: the
runtime's facts; the direction flag clear; the frame and the stack data memory, none of the runtime's, a live block's or
a GOT slot's; the read-only data the same, and off the stack. -/
structure StartOk [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) : Prop where
  rt : RtAt rt σ0 m0.dmem
  df : m0.df = false
  low : S ≤ (rspOf m0).toNat
  top : (rspOf m0).toNat + 2888 ≤ 2 ^ 64
  stk : ∀ q, Frm S m0 q → Far σ0 m0 q ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i
  rod : ∀ r ∈ rodT, NoWrap (addrOf r.1) r.2 ∧ ∀ q, InRange (addrOf r.1) r.2 q → Far σ0 m0 q ∧ ¬Frm S m0 q

/-- **The heap of the run** at `d`, the runtime at `σ`. -/
structure Run [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData)
    (old new : List (BitVec 64 × Nat)) (txt : List (BitVec 64 × List UInt8)) (σ : RtState) (d : MachineData) :
    Prop where
  heap : Heap rt σ0 m0 (Stk S m0) old new txt σ d
  taken : ∀ b ∈ old, b ∈ σ0.live
  hole : HoleKept m0 d
  df : d.df = false

/-- **The machine at the cut `c`** of the code placed at `k`, with the ghosts `g` and the facts `P`. The frame clauses
of `At2` say nothing here: `Run` has them. -/
abbrev AtC [Host] (k : Nat) (m0 : MachineData) (c : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 8 (fun _ => True) (fun _ _ => True) c P g st (some fun _ => True)

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 σ σ' : RtState} {m0 d d' : MachineData}
  {old new : List (BitVec 64 × Nat)} {txt txt' : List (BitVec 64 × List UInt8)}

theorem Run.start (h0 : StartOk rt S σ0 m0) : Run rt S σ0 m0 [] [] [] σ0 m0 :=
  ⟨Heap.init h0.rt, fun _ h => absurd h List.not_mem_nil, HoleKept.refl _, h0.df⟩

omit [Kraken.Labels] in
theorem Far.not_base {q : BitVec 64} (hq : Far σ0 m0 q) (ho : ∀ b ∈ old, b ∈ σ0.live) :
    ¬HeapBase σ0 m0 old q := by
  rintro (h | h | ⟨b, hb, h⟩)
  · exact hq.2.1 h
  · exact not_none_of_some hq.1 h
  · exact hq.2.2 b (ho b hb) h

theorem Run.stOk (h0 : StartOk rt S σ0 m0) (h : Run rt S σ0 m0 old new txt σ d) : StOk σ0 m0 old (Stk S m0) :=
  fun q hq => ⟨(h0.stk q hq.1).1.not_base h.taken, (h0.stk q hq.1).2⟩

/-- **A byte that was neither the runtime's nor a block's** is still so. -/
theorem Run.far (h : Run rt S σ0 m0 old new txt σ d) {q : BitVec 64} (hq : Far σ0 m0 q) :
    (d.dmem.get? q).isSome ∧ ¬σ.own q ∧ ∀ b ∈ σ.live, ¬InRange b.1 b.2 q := by
  have hb := hq.not_base h.taken
  refine ⟨h.heap.kept q (fun hx => ?_) hq.1, fun ho => hb (h.heap.own q ho), fun b hl hin => ?_⟩
  · exact hb (hx.elim .inl fun hx => .inr (.inr hx))
  · rcases (h.heap.live b).mp hl with hx | hx
    · exact hq.2.2 b hx.1 hin
    · exact hb (h.heap.base b hx q hin)

/-- Such a byte off the stack is as at the start. -/
theorem Run.far_same (h : Run rt S σ0 m0 old new txt σ d) {q : BitVec 64} (hq : Far σ0 m0 q) (hs : ¬Stk S m0 q) :
    d.dmem.get? q = m0.dmem.get? q := h.heap.mem (hq.not_base h.taken) hs

/-- The GOT slots are such bytes. -/
theorem StartOk.got (h0 : StartOk rt S σ0 m0) {l : Label} (hl : l ∈ runtimeSyms) :
    WordAt m0.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8 ∧
      ∀ q, InRange (gotAddr l) 8 q → Far σ0 m0 q ∧ ¬Frm S m0 q := by
  obtain ⟨hw, hn, ho⟩ := h0.rt.2.2.1 l hl
  refine ⟨hw, hn, fun q hq => ?_⟩
  obtain ⟨i, hi, rfl⟩ := exists_off (b := (gotAddr l, 8)) hq
  exact ⟨⟨hw.1 i hi, ho i hi, fun b hb => h0.rt.2.2.2.1 b hb l hl i hi⟩, fun hs => (h0.stk _ hs).2 l hl i hi rfl⟩

/-- Each label region of the cuts. -/
theorem StartOk.lab (h0 : StartOk rt S σ0 m0) : ∀ r ∈ labT, NoWrap (addrOf r.1) r.2 ∧
    ∀ q, InRange (addrOf r.1) r.2 q → Far σ0 m0 q ∧ ¬Frm S m0 q := fun r hr => by
  rcases List.mem_append.mp hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (h0.got (l := "malloc") (by decide)).2
    · exact (h0.got (l := "free") (by decide)).2
    · exact (h0.got (l := "memcpy") (by decide)).2
  · exact h0.rod r hr

/-- The stack below the frame, as a callee entered with RSP 8 below the frame has it. -/
theorem scratch_stk (h0 : StartOk rt S σ0 m0) (hS : Sr + 8 ≤ S) (hd : rspOf d = fragBase m0) {q : BitVec 64}
    (hq : scratchRet d Sr q) : Frm S m0 q ∧ q.toNat < (rspOf m0).toNat := by
  have h1 := h0.low
  have h2 := h0.top
  have hb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 8 - Sr := by
    rw [hd, Fragment.sub_toNat (by rw [hb]; omega), hb]
  unfold scratchRet at hq
  rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub]; omega), hsub] at hq
  unfold Frm
  omega

/-- The callee's stack below its return slot. -/
theorem scratch_low (h0 : StartOk rt S σ0 m0) (hS : Sr + 8 ≤ S) (hd : rspOf d = fragBase m0) {q : BitVec 64}
    (hq : scratch d Sr q) : Stk S m0 q ∧ q.toNat + 8 < (rspOf m0).toNat := by
  have h1 := h0.low
  have h2 := h0.top
  have hb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 8 - Sr := by
    rw [hd, Fragment.sub_toNat (by rw [hb]; omega), hb]
  unfold scratch at hq
  rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub]; omega), hsub] at hq
  exact ⟨⟨by unfold Frm; omega, .inl (by omega)⟩, by omega⟩

/-- **The runtime's precondition at a call** with `Sr` bytes of stack. -/
theorem Run.pre (h0 : StartOk rt S σ0 m0) (h : Run rt S σ0 m0 old new txt σ d) (hS : Sr + 8 ≤ S)
    (hd : rspOf d = fragBase m0) : RtPre rt Sr σ d := by
  have h1 := h0.low
  have h2 := h0.top
  have hb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 8 - Sr := by
    rw [hd, Fragment.sub_toNat (by rw [hb]; omega), hb]
  refine ⟨⟨by rw [hd, hb]; omega, by rw [hd, hb]; omega, fun i hi => ?_⟩, h.heap.rtAt.1, h.heap.rtAt.2.1,
    fun q hq => (h.far (h0.stk q (scratch_stk h0 hS hd hq).1).1).2.1, h.heap.rtAt.2.2,
    fun l hl i hi hq => (h0.stk _ (scratch_stk h0 hS hd hq).1).2 l hl i hi rfl⟩
  refine (h.far (h0.stk _ (scratch_stk h0 hS hd (?_ : scratchRet d Sr _)).1).1).1
  unfold scratchRet InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- What a call into the runtime, or a call that writes one block, may change. -/
def CallCh (σ : RtState) (Sr : Nat) (d : MachineData) (q : BitVec 64) : Prop :=
  σ.own q ∨ scratch d Sr q ∨ (∃ b ∈ σ.live, InRange b.1 b.2 q) ∨ (d.dmem.get? q).isNone

/-- **`malloc`**, or a function with its contract: null, or a new block. -/
theorem Run.malloc (h0 : StartOk rt S σ0 m0) (h : Run rt S σ0 m0 old new txt σ d) (hS : Sr + 8 ≤ S)
    (hd : rspOf d = fragBase m0) {p : BitVec 64} {n : Nat} {al : BitVec 64 → Prop} (hn : 0 < n)
    (hp : Allocated rt Sr σ σ' d d' p n al) (hdf : d'.df = false) :
    SameOutside d.dmem d'.dmem (CallCh σ Sr d) ∧ (p = 0 ∧ Run rt S σ0 m0 old new txt σ' d' ∨
      p ≠ 0 ∧ al p ∧ Run rt S σ0 m0 old ((p, n) :: new) txt σ' d') := by
  refine ⟨hp.1.2.2.2.1.mono fun q hq => ?_, ?_⟩
  · rcases hq with hq | hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact hq.elim
    · exact .inr (.inr (.inr hq))
  · exact (h.heap.malloc (h.stOk h0) hn hp fun q hq => (scratch_low h0 hS hd hq).1).imp
      (fun ⟨h1, h2⟩ => ⟨h1, h2, h.taken, h.hole.trans hp.2.2, hdf⟩)
      fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3, h.taken, h.hole.trans hp.2.2, hdf⟩

/-- `free`'s change of memory. -/
theorem free_ch {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    (hp : RtPostRel rt Sr σ σ' (InRange b.1 b.2) (InRange b.1 b.2) d d') :
    SameOutside d.dmem d'.dmem (CallCh σ Sr d) := hp.2.2.2.1.mono fun q hq => by
  rcases hq with hq | hq | hq | hq
  · exact .inl hq
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inl ⟨b, hb, hq⟩))
  · exact .inr (.inr (.inr hq))

/-- What `free`'s contract says of a block that is not null. -/
theorem free_post {b : BitVec 64 × Nat} (hr : reg d .rdi = b.1) (hb : b.1 ≠ 0) (hp : FreePost rt Sr σ b.2 d d') :
    ∃ σ', RtPostRel rt Sr σ σ' (InRange b.1 b.2) (InRange b.1 b.2) d d' ∧ σ'.live = σ.live.erase b ∧
      HoleKept d d' := by
  obtain ⟨σ', h, hh⟩ := hp
  rw [hr] at h
  rcases h with ⟨h1, -⟩ | ⟨-, h1, h2⟩
  · exact absurd h1 hb
  · exact ⟨σ', h1, h2, hh⟩

/-- `free`'s precondition for a live block. -/
theorem Run.freePre (h0 : StartOk rt S σ0 m0) (h : Run rt S σ0 m0 old new txt σ d) (hS : Sr + 8 ≤ S)
    (hd : rspOf d = fragBase m0) {b : BitVec 64 × Nat} (hr : reg d .rdi = b.1) (hb : b ∈ σ.live) :
    FreePre rt Sr σ b.2 d := by
  have hl := h.heap.rtAt.2.1.2.2 b hb
  refine ⟨h.pre h0 hS hd, .inr ?_⟩
  rw [hr]
  exact ⟨hb, hl.1, hl.2.1, fun i hi hs =>
    (h.far (h0.stk _ (scratch_stk h0 hS hd hs).1).1).2.2 b hb (inRange_lt hi)⟩

/-- **`free` of a block that was live at the start.** -/
theorem Run.take (h0 : StartOk rt S σ0 m0) (h : Run rt S σ0 m0 old new txt σ d) (hS : Sr + 8 ≤ S)
    (hd : rspOf d = fragBase m0) {b : BitVec 64 × Nat} (hb : b ∈ σ0.live) (hbo : b ∉ old)
    (hr : reg d .rdi = b.1) (hp : FreePost rt Sr σ b.2 d d') (hdf : d'.df = false) :
    SameOutside d.dmem d'.dmem (CallCh σ Sr d) ∧ ∃ σ', Run rt S σ0 m0 (b :: old) new txt σ' d' := by
  have hlv : b ∈ σ.live := (h.heap.live b).mpr (.inl ⟨hb, hbo⟩)
  obtain ⟨σ', h1, h2, h3⟩ := free_post hr (h.heap.rtAt.2.1.2.2 b hlv).2.2.1 hp
  exact ⟨free_ch hlv h1, σ', h.heap.take (h.stOk h0) hb hbo h1 h2 fun q hq => (scratch_low h0 hS hd hq).1,
    fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hb) (h.taken x), h.hole.trans h3, hdf⟩

/-- **`free` of a new block.** -/
theorem Run.free (h0 : StartOk rt S σ0 m0) (h : Run rt S σ0 m0 old new txt σ d) (hS : Sr + 8 ≤ S)
    (hd : rspOf d = fragBase m0) {b : BitVec 64 × Nat} (hb : b ∈ new) (hr : reg d .rdi = b.1)
    (hp : FreePost rt Sr σ b.2 d d') (hdf : d'.df = false) {new' : List (BitVec 64 × Nat)}
    (hnew : ∀ x, x ∈ new' ↔ x ∈ new ∧ x ≠ b) (ht : ∀ t ∈ txt', t ∈ txt ∧ ∃ x ∈ new', TxtIn t x) :
    SameOutside d.dmem d'.dmem (CallCh σ Sr d) ∧ ∃ σ', Run rt S σ0 m0 old new' txt' σ' d' := by
  have hlv := h.heap.mem_live hb
  obtain ⟨σ', h1, h2, h3⟩ := free_post hr (h.heap.rtAt.2.1.2.2 b hlv).2.2.1 hp
  exact ⟨free_ch hlv h1, σ', h.heap.free (h.stOk h0) hb h1 h2 (fun q hq => (scratch_low h0 hS hd hq).1) hnew ht,
    h.taken, h.hole.trans h3, hdf⟩

/-- **The code's own writes**, in the frame and in new blocks. -/
theorem Run.write (h0 : StartOk rt S σ0 m0) (h : Run rt S σ0 m0 old new txt σ d) {W : BitVec 64 → Prop}
    (hso : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    (hW : ∀ q, W q → Stk S m0 q ∨ ∃ b ∈ new, InRange b.1 b.2 q)
    (ht : ∀ t ∈ txt', (t ∈ txt ∧ ∀ i < t.2.length, ¬W (t.1 + BitVec.ofNat 64 i)) ∨
      (∃ b ∈ new, TxtIn t b) ∧ BytesAt d'.dmem t.1 t.2) : Run rt S σ0 m0 old new txt' σ d' := by
  refine ⟨h.heap.write (h.stOk h0) hso hk hW ht, h.taken, h.hole.trans (HoleKept.of_sameOutside hso fun q hq => ?_),
    hdf.trans h.df⟩
  rcases hW q hq with hq | ⟨b, hb, hq⟩
  · exact (h.far (h0.stk q hq.1).1).1
  · exact (h.heap.blk hb hq).1

/-- A string in a new block has no byte of the stack. -/
theorem Run.txt_stk (h0 : StartOk rt S σ0 m0) (h : Run rt S σ0 m0 old new txt σ d) {t : BitVec 64 × List UInt8}
    (ht : t ∈ txt) {i : Nat} (hi : i < t.2.length) : ¬Stk S m0 (t.1 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨b, hb, hin⟩, -⟩ := h.heap.txt t ht
  exact h.heap.st_off (h.stOk h0) hb (hin.byte hi)

end

/-! ## A walk's leaf and a call -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 : MachineData}
  {old new : List (BitVec 64 × Nat)} {txt txt' : List (BitVec 64 × List UInt8)} {A B : Cut2}
  {PA PB : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}

/-- The limits of a walk that writes in the frame only: the callees' return slot and `dirtR`. -/
def limF : List (Nat × Nat × Nat) := (0, 0, 8) :: dirtR.map fun r => (0, r.1 + 8, r.2 + 8)

theorem base0 (hA : AtC k m0 A PA g st) (h0 : A.rs[0]? = some (17, 2896)) :
    (A.envAt k g st.data).regions[0]? = some (fragBase m0, 2896) := Fragment.region0 (size := 2888) hA h0 st.data

theorem limF_stk (h0 : StartOk rt S σ0 m0) (hS : 8 ≤ S) (hA : AtC k m0 A PA g st) (hr : A.rs[0]? = some (17, 2896))
    {q : BitVec 64} (hq : InLim (A.envAt k g st.data) limF q) : Stk S m0 q := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := hq
  have h3 := h0.low
  have hfb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hle : ∀ r ∈ dirtR, r.2 ≤ 2888 := by decide
  rcases List.mem_cons.mp hp with rfl | hp
  · rw [base0 hA hr] at hb
    cases hb
    dsimp only at h1 h2
    rw [hfb] at h1 h2
    exact ⟨by unfold Frm; omega, .inl (by omega)⟩
  · obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hp
    rw [base0 hA hr] at hb
    cases hb
    dsimp only at h1 h2
    rw [hfb] at h1 h2
    have := hle r hr'
    exact ⟨by unfold Frm; omega, .inr ⟨r, hr', by omega, by omega⟩⟩

/-- **`Run` across a walk that writes in the frame only.** -/
theorem Run.leafF (h0 : StartOk rt S σ0 m0) (hS : 8 ≤ S) (hA : AtC k m0 A PA g st)
    (hr : A.rs[0]? = some (17, 2896)) (h : Run rt S σ0 m0 old new txt σ st.data)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy limF = true) :
    Run rt S σ0 m0 old new txt σ st'.data :=
  h.write h0 (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) hm.df
    (fun _ hq => .inl (limF_stk h0 hS hA hr hq)) fun _ ht => .inl ⟨ht, fun _ hi hq =>
      h.txt_stk h0 ht hi (limF_stk h0 hS hA hr hq)⟩

/-- **A walk's leaf at a cut** `B`: its regions from `p` on are new. -/
theorem edge (hA : AtC k m0 A PA g st) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs A B p Sy lim = true) (hborn : B.born = List.range B.rs.length)
    (hnew : ∀ r, p ≤ r → ∀ b n, (B.regions (gOf σs (A.envAt k g st.data)))[r]? = some (b, n) →
      Mapped st'.data.dmem b n ∧ NoWrap b n ∧ ∀ r2 b2 n2, r2 ≠ r →
        (B.regions (gOf σs (A.envAt k g st.data)))[r2]? = some (b2, n2) → Apart b n b2 n2)
    (hal : B.aliases = [])
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σs (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : PB (gOf σs (A.envAt k g st.data)) st'.data) :
    AtC k m0 B PB (gOf σs (A.envAt k g st.data)) st' := by
  refine At2.next hA hm hpc hok (fun r hr b n hb => ?_) (fun q hq => by rw [hal] at hq; cases hq) hbd
    (fun _ _ => .inr trivial) hP
  obtain ⟨h1, h2, h3⟩ := hnew r hr b n hb
  refine ⟨h1, h2, fun r2 b2 n2 hne hb2 _ => h3 r2 b2 n2 hne hb2, fun hn => absurd ?_ hn, fun _ _ _ => .inl trivial⟩
  rw [hborn]
  exact List.mem_range.mpr (regions_lt hb)

/-- **A call's return at a cut** `B`. The callee changes no byte of a region of `A` and keeps the callee-saved
registers. -/
theorem callR (hA : AtC k m0 A PA g st) {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (hspec : Spec (Kraken.Labels.label! l) Pc Qc) (hPc : Pc st1.data)
    (hi : B.i = i) {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs res [] A B B.rs.length Sy lim [] [] = true) (hal : B.aliases = [])
    (hQ : ∀ st2 : MachineState, Qc st1.data st2.data →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) ∧
      (∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n,
        st2.data.dmem.get? (b + BitVec.ofNat 64 i) = st1.data.dmem.get? (b + BitVec.ofNat 64 i)) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gC σs res [] (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      PB (gC σs res [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', AtC k m0 B PB g' st2) st1 := by
  refine Eventually.mono (At2.call (H' := fun _ _ => True) (P' := PB) hA hm hpc hspec hPc hi
    (Rc := fun a => ¬∃ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) ∧ ∃ i < n,
      a = b + BitVec.ofNat 64 i) (clim := []) hok fun st2 hq => ?_) fun _ h => ⟨_, h⟩
  obtain ⟨h1, h2, h3, h4⟩ := hQ st2 hq
  have hsame : ∀ a, (∃ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) ∧ ∃ i < n,
      a = b + BitVec.ofNat 64 i) → st2.data.dmem.get? a = st1.data.dmem.get? a := by
    rintro a ⟨r, b, n, hb, i, hi, rfl⟩
    exact h2 r b n hb i hi
  refine ⟨⟨fun a ha => ?_, fun _ _ => .inl trivial, fun r b n hb i hi hn => hn ⟨r, b, n, hb, i, hi, rfl⟩,
    fun a ha hs => ?_, h1⟩, (fun c hc => absurd hc List.not_mem_nil), fresh2_none (Nat.le_refl _),
    (fun q hq => by rw [hal] at hq; cases hq), h3, fun _ _ => .inr (.inl trivial), h4⟩
  · exact hsame a (Classical.byContradiction fun hn => ha (.inr (.inl hn)))
  · rw [hsame a (Classical.byContradiction fun hn => ha ⟨hn, .inl trivial⟩)]
    exact hs

/-- **The static regions at a cut**: region `r` is the frame, or the label region `r - 1` of `labT`. -/
theorem static_at (hA : AtC k m0 A PA g st) {rs : List (Nat × Nat)} (hr : A.rs = rsS ++ rs) (hl : A.labels = labS)
    {r : Nat} {b : BitVec 64} {n : Nat} (hr8 : r < 8) (hb : (A.regions g)[r]? = some (b, n)) :
    (b = fragBase m0 ∧ n = 2896) ∨ ∃ x ∈ labT, b = addrOf x.1 ∧ n = x.2 := by
  have h17 : g 17 = fragBase m0 := Fragment.base17 hA
  have hlab : ∀ (l : Label) (j : Nat), labS.lookup l = some j → ((A.regions g)[j]?.map (·.1)).getD 0 = addrOf l :=
    fun l j h => hA.m.labels l j (by show A.labels.lookup l = some j; rw [hl]; exact h)
  rw [Cut.regions_get, hr] at hb
  simp only [Cut.regions_get, hr] at hlab
  match r, hb with
  | 0, hb => cases hb; exact .inl ⟨h17, rfl⟩
  | 1, hb => cases hb; exact .inr ⟨(gotLabel "malloc", 8), by decide, hlab (gotLabel "malloc") 1 (by decide), rfl⟩
  | 2, hb => cases hb; exact .inr ⟨(gotLabel "free", 8), by decide, hlab (gotLabel "free") 2 (by decide), rfl⟩
  | 3, hb => cases hb; exact .inr ⟨(gotLabel "memcpy", 8), by decide, hlab (gotLabel "memcpy") 3 (by decide), rfl⟩
  | 4, hb =>
    cases hb
    exact .inr ⟨(globalColumnBasesLabel, 48), by decide, hlab globalColumnBasesLabel 4 (by decide), rfl⟩
  | 5, hb => cases hb; exact .inr ⟨(".LCPI325_5", 32), by decide, hlab ".LCPI325_5" 5 (by decide), rfl⟩
  | 6, hb => cases hb; exact .inr ⟨(".LCPI325_6", 32), by decide, hlab ".LCPI325_6" 6 (by decide), rfl⟩
  | 7, hb => cases hb; exact .inr ⟨(".LCPI325_7", 32), by decide, hlab ".LCPI325_7" 7 (by decide), rfl⟩
  | _ + 8, _ => omega

/-- **No byte of a static region is one that a call changes.** -/
theorem static_same (h0 : StartOk rt S σ0 m0) (hS : Sr + 8 ≤ S) (hA : AtC k m0 A PA g st)
    {rs : List (Nat × Nat)} (hr : A.rs = rsS ++ rs) (hl : A.labels = labS) {d1 d2 : MachineData}
    (h : Run rt S σ0 m0 old new txt σ d1) (hd : rspOf d1 = fragBase m0)
    (hs : SameOutside d1.dmem d2.dmem (CallCh σ Sr d1)) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr8 : r < 8) (hb : (A.regions g)[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    d2.dmem.get? (b + BitVec.ofNat 64 i) = d1.dmem.get? (b + BitVec.ofNat 64 i) := by
  have h1 := h0.low
  have h2 := h0.top
  have key : Far σ0 m0 (b + BitVec.ofNat 64 i) ∧ (¬Frm S m0 (b + BitVec.ofNat 64 i) ∨
      (rspOf m0).toNat ≤ (b + BitVec.ofNat 64 i).toNat + 8) := by
    rcases static_at hA hr hl hr8 hb with ⟨rfl, rfl⟩ | ⟨x, hx, rfl, rfl⟩
    · have hbn := Fragment.fragBase_toNat (m := m0) (by omega)
      have : (fragBase m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 8 + i := by
        rw [← hbn]
        exact toNat_add_ofNat _ _ (by omega)
      exact ⟨(h0.stk _ (by unfold Frm; omega)).1, .inr (by omega)⟩
    · have := (h0.lab x hx).2 _ (inRange_lt hi)
      exact ⟨this.1, .inl this.2⟩
  refine hs _ fun hq => ?_
  have hf := h.far key.1
  rcases hq with hq | hq | ⟨b', hb', hq⟩ | hq
  · exact hf.2.1 hq
  · have := scratch_low h0 hS hd hq
    exact key.2.elim (fun h => h this.1.1) fun h => by omega
  · exact hf.2.2 b' hb' hq
  · exact not_none_of_some hf.1 hq

/-- **A call's return at a cut**, for a callee whose changes are `CallCh`, and that changes no region past the static
ones. -/
theorem callC (h0 : StartOk rt S σ0 m0) (hS : Sr + 8 ≤ S) (hA : AtC k m0 A PA g st) {rs : List (Nat × Nat)}
    (hr : A.rs = rsS ++ rs) (hl : A.labels = labS) {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (h : Run rt S σ0 m0 old new txt σ st1.data) (hd : rspOf st1.data = fragBase m0)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (hspec : Spec (Kraken.Labels.label! l) Pc Qc) (hPc : Pc st1.data)
    (hi : B.i = i) {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs res [] A B B.rs.length Sy lim [] [] = true) (hal : B.aliases = [])
    (hQ : ∀ st2 : MachineState, Qc st1.data st2.data →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) ∧
      SameOutside st1.data.dmem st2.data.dmem (CallCh σ Sr st1.data) ∧
      (∀ (r : Nat) (b : BitVec 64) (n : Nat), 8 ≤ r → (A.regions g)[r]? = some (b, n) → ∀ i < n,
        st2.data.dmem.get? (b + BitVec.ofNat 64 i) = st1.data.dmem.get? (b + BitVec.ofNat 64 i)) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gC σs res [] (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      PB (gC σs res [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', AtC k m0 B PB g' st2) st1 :=
  callR hA hm hpc hspec hPc hi hok hal fun st2 hq => by
    obtain ⟨h1, h2, h3, h4⟩ := hQ st2 hq
    refine ⟨h1, fun r b n hb i hi => ?_, h4⟩
    rcases Nat.lt_or_ge r 8 with h8 | h8
    · exact static_same h0 hS hA hr hl h hd h2 h8 hb hi
    · exact h3 r b n h8 hb i hi

/-- RSP at a call from a cut whose region 0 is the frame. -/
theorem call_rsp (hA : AtC k m0 A PA g st) (hr : A.rs[0]? = some (17, 2896)) {d1 : MachineData}
    (hm : Match (A.envAt k g st.data) Sy d1) (hs : Sy.reg .rsp = some (.ptr 0 0)) : rspOf d1 = fragBase m0 := by
  rw [show rspOf d1 = _ from hm.regs .rsp _ hs]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (base0 hA hr)]
  exact BitVec.add_zero _

end

end

end ProverAsm.Layout.X64.Wiring
