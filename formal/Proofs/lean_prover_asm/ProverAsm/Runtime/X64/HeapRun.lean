module

public import ProverAsm.Runtime.X64.HeapTrack
public import ProverAsm.Runtime.X64.AllocStop
public import ProverAsm.Runtime.Hole
public import ProverAsm.Runtime.Fragment
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Div

/-!
# A cut with the run's heap

For code that calls `malloc`, `free` and other functions that own heap blocks, and no dispatch. Two parts describe a
state `d` of the code, against the state `m0` at its start:

- `AtC`: the machine is at a cut (`At2`): its registers, the words that the cut knows, its regions. It says nothing of
  the other memory;
- `Run`: the heap (`Heap`): the blocks of `m0` that the code took back (`old`), those that it holds (`new`) with byte
  strings in them (`txt`). All other writes are in the frame and the callees' stack (`Stk`). The hole is left alone.

A `Site` has what is common to all cuts of one piece of code: its frame, the ranges of the frame that it writes, the GOT
slots and the read-only data that it reads. These are the first regions of every cut (`Site.rsS`). A cut's other regions
lie in live blocks (`Pieces`).

- `Run.leaf`, `edge`: a walk from a cut to a cut; `Run.write` for its writes in blocks;
- `Run.malloc`, `Run.free`, `Run.take`, `Run.swap`: the heap across a call; `retC`: the cut after it.

The code may be a part of a function (`fsz = 8`, the frame above RSP) or a function (`fsz` the bytes that it pushes and
8 more). In both, region 0 begins with the 8 bytes of a callee's return address.
-/

namespace ProverAsm.Runtime.HeapRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

@[expose] public section

/-! ## The site -/

/-- **What the cuts of one piece of code have in common.** Region 0 is `size` bytes from `fsz` below the start's RSP;
the code writes its first 8 bytes and the ranges `dirt`. `got` are the functions that it calls through the GOT, `rod`
the read-only data. -/
structure Site where
  fsz : Nat
  size : Nat
  dirt : List (Nat × Nat)
  got : List Label
  rod : List (Label × Nat)

namespace Site

variable (s : Site)

/-- The label regions, in the order of the cuts' regions from 1. -/
def labT : List (Label × Nat) := s.got.map (fun l => (gotLabel l, 8)) ++ s.rod

/-- The number of the regions that every cut has. -/
def n0 : Nat := s.labT.length + 1

/-- The regions of every cut: the frame (ghost 17), then `labT` (ghosts from 18). -/
def rsS : List (Nat × Nat) := (17, s.size) :: s.labT.zipIdx.map fun x => (18 + x.2, x.1.2)

/-- Their labels. -/
def labS : List (Label × Nat) := s.labT.zipIdx.map fun x => (x.1.1, x.2 + 1)

/-- The GOT slots' words. -/
def wordS : List Write := s.got.zipIdx.map fun x => ⟨x.2 + 1, 0, 8, .label x.1⟩

/-- A cut at `i`, with the regions `rs` after the common ones; `ro` are the read-only ones among them. RSP is 8 bytes
into region 0. -/
def cut (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) (rs : List (Nat × Nat) := [])
    (ro : List Nat := []) (sp : Nat := 8) : Cut2 where
  i := i
  rs := s.rsS ++ rs
  regs := (.rsp, .ptr 0 sp) :: regs
  words := words ++ s.wordS
  labels := s.labS
  ro := (List.range s.labT.length).map (· + 1) ++ ro
  born := List.range (s.rsS ++ rs).length
  ret := ret

/-- The shape of a cut of the site. -/
structure IsCut (c : Cut2) (rs : List (Nat × Nat)) : Prop where
  rs : c.rs = s.rsS ++ rs
  labels : c.labels = s.labS
  aliases : c.aliases = []
  bounds : c.bounds = []
  born : c.born = List.range c.rs.length
  ro : ∀ r, 0 < r → r < s.n0 → r ∈ c.ro

theorem cut_is (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat) (rs : List (Nat × Nat))
    (ro : List Nat) (sp : Nat) : s.IsCut (s.cut i regs words ret rs ro sp) rs :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun r h1 h2 => List.mem_append_left _ (List.mem_map.mpr
    ⟨r - 1, List.mem_range.mpr (by unfold n0 at h2; omega), by omega⟩)⟩

/-- What the site's data must satisfy, checked once. -/
structure Ok : Prop where
  size : 8 ≤ s.size
  dirt : ∀ r ∈ s.dirt, r.2 ≤ s.size
  got : ∀ l ∈ s.got, l ∈ runtimeSyms
  labs : ∀ x ∈ s.labT.zipIdx, s.labS.lookup x.1.1 = some (x.2 + 1)
  few : s.labT.length ≤ 12

/-- The base of region 0. -/
abbrev base (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 s.fsz

/-- A byte of region 0 or of the `S` bytes below it. -/
def Frm (S : Nat) (m0 : MachineData) (q : BitVec 64) : Prop :=
  (s.base m0).toNat ≤ q.toNat + S ∧ q.toNat < (s.base m0).toNat + s.size

/-- **A byte that the code may write by its stack pointer**: below region 0, a callee's return address, or in `dirt`. -/
def Stk (S : Nat) (m0 : MachineData) (q : BitVec 64) : Prop :=
  s.Frm S m0 q ∧ (q.toNat < (s.base m0).toNat + 8 ∨ ∃ r ∈ s.dirt, (s.base m0).toNat + r.1 ≤ q.toNat ∧
    q.toNat < (s.base m0).toNat + r.2)

end Site

/-- A byte of data memory that is neither the runtime's nor a live block's at the start. -/
def Far (σ0 : RtState) (m0 : MachineData) (q : BitVec 64) : Prop :=
  (m0.dmem.get? q).isSome ∧ ¬σ0.own q ∧ ∀ b ∈ σ0.live, ¬InRange b.1 b.2 q

/-- A word's bytes. -/
theorem word_byte {d : DataMem} {a v : BitVec 64} (h : WordAt d a 8 v.toNat) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 i) = some (byteOf v i) := by
  have h256 : 2 ^ (8 * i) = 256 ^ i := Nat.pow_mul 2 8 i
  rw [h.byte hi]
  show some (UInt8.ofNat _) = some (UInt8.ofNat _)
  rw [h256]

/-- **What a run asks of its start** `m0`, with the runtime at `σ0` and `S` bytes of stack below region 0: the
runtime's facts; the direction flag clear; region 0 and the stack data memory, none of the runtime's, a live block's or
a GOT slot's; the read-only data the same, and off the stack. -/
structure StartOk [Kraken.Labels] (s : Site) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) : Prop where
  rt : RtAt rt σ0 m0.dmem
  df : m0.df = false
  low : S + s.fsz ≤ (rspOf m0).toNat
  top : (s.base m0).toNat + s.size ≤ 2 ^ 64
  stk : ∀ q, s.Frm S m0 q → Far σ0 m0 q ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i
  rod : ∀ r ∈ s.rod, NoWrap (addrOf r.1) r.2 ∧ ∀ q, InRange (addrOf r.1) r.2 q → Far σ0 m0 q ∧ ¬s.Frm S m0 q

/-- **The heap of the run** at `d`, the runtime at `σ`. -/
structure Run [Kraken.Labels] (s : Site) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData)
    (old new : List (BitVec 64 × Nat)) (txt : List (BitVec 64 × List UInt8)) (σ : RtState) (d : MachineData) :
    Prop where
  heap : Heap rt σ0 m0 (s.Stk S m0) old new txt σ d
  taken : ∀ b ∈ old, b ∈ σ0.live
  hole : HoleKept m0 d
  df : d.df = false

/-- **The machine at the cut `c`** of the code placed at `k`, with the ghosts `g`. The frame clauses of `At2` say
nothing here: `Run` has them. -/
abbrev AtC [Host] (s : Site) (k : Nat) (m0 : MachineData) (c : Cut2) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 s.fsz (fun _ => True) (fun _ _ => True) c (fun _ _ => True) g st (some fun _ => True)

section
variable [Kraken.Labels] {s : Site} {rt : Runtime} {S Sr : Nat} {σ0 σ σ' : RtState} {m0 d d' : MachineData}
  {old new : List (BitVec 64 × Nat)} {txt txt' : List (BitVec 64 × List UInt8)}

theorem StartOk.base_toNat (h0 : StartOk s rt S σ0 m0) : (s.base m0).toNat = (rspOf m0).toNat - s.fsz :=
  Fragment.sub_toNat (by have := h0.low; omega)

theorem StartOk.lowB (h0 : StartOk s rt S σ0 m0) : S ≤ (s.base m0).toNat := by
  have := h0.low
  rw [h0.base_toNat]
  omega

theorem Run.start (h0 : StartOk s rt S σ0 m0) : Run s rt S σ0 m0 [] [] [] σ0 m0 :=
  ⟨Heap.init h0.rt, fun _ h => absurd h List.not_mem_nil, HoleKept.refl _, h0.df⟩

/-- **A run that takes blocks `bs` of its caller**: they are its own from the start, with their bytes. -/
theorem Run.start_with (h0 : StartOk s rt S σ0 m0) {bs : List (BitVec 64 × Nat)} (hbs : ∀ b ∈ bs, b ∈ σ0.live) :
    Run s rt S σ0 m0 bs bs (bs.map fun b => (b.1, NativeRustcX64.bytesOf m0.dmem b.1 b.2)) σ0 m0 where
  heap := {
    rtAt := h0.rt
    thr := ⟨rfl, rfl⟩
    kept := fun _ _ hs => hs
    same := fun _ _ => rfl
    own := fun _ hq => .inl hq
    live := fun b => ⟨fun hb => (Classical.em (b ∈ bs)).elim .inr fun hn => .inl ⟨hb, hn⟩,
      fun hb => hb.elim (·.1) (hbs b)⟩
    base := fun b hb q hq => .inr (.inr ⟨b, hb, hq⟩)
    fresh := fun b hb h => h.2 hb
    txt := fun t ht => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
      refine ⟨⟨b, hb, .self b _ (by simp [NativeRustcX64.bytesOf])⟩, fun i hi => ?_⟩
      simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
      have hm := (h0.rt.2.1.2.2 b (hbs b hb)).1 i hi
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hm
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
      rw [hy, Option.getD_some] }
  taken := hbs
  hole := HoleKept.refl _
  df := h0.df

omit [Kraken.Labels] in
theorem Far.not_base {q : BitVec 64} (hq : Far σ0 m0 q) (ho : ∀ b ∈ old, b ∈ σ0.live) :
    ¬HeapBase σ0 m0 old q := by
  rintro (h | h | ⟨b, hb, h⟩)
  · exact hq.2.1 h
  · exact not_none_of_some hq.1 h
  · exact hq.2.2 b (ho b hb) h

theorem Run.stOk (h0 : StartOk s rt S σ0 m0) (h : Run s rt S σ0 m0 old new txt σ d) : StOk σ0 m0 old (s.Stk S m0) :=
  fun q hq => ⟨(h0.stk q hq.1).1.not_base h.taken, (h0.stk q hq.1).2⟩

/-- **A byte that was neither the runtime's nor a block's** is still so. -/
theorem Run.far (h : Run s rt S σ0 m0 old new txt σ d) {q : BitVec 64} (hq : Far σ0 m0 q) :
    (d.dmem.get? q).isSome ∧ ¬σ.own q ∧ ∀ b ∈ σ.live, ¬InRange b.1 b.2 q := by
  have hb := hq.not_base h.taken
  refine ⟨h.heap.kept q (fun hx => ?_) hq.1, fun ho => hb (h.heap.own q ho), fun b hl hin => ?_⟩
  · exact hb (hx.elim .inl fun hx => .inr (.inr hx))
  · rcases (h.heap.live b).mp hl with hx | hx
    · exact hq.2.2 b hx.1 hin
    · exact hb (h.heap.base b hx q hin)

/-- Such a byte that the code does not write is as at the start. -/
theorem Run.far_same (h : Run s rt S σ0 m0 old new txt σ d) {q : BitVec 64} (hq : Far σ0 m0 q)
    (hs : ¬s.Stk S m0 q) : d.dmem.get? q = m0.dmem.get? q := h.heap.mem (hq.not_base h.taken) hs

/-- The GOT slots are such bytes. -/
theorem StartOk.got (h0 : StartOk s rt S σ0 m0) {l : Label} (hl : l ∈ runtimeSyms) :
    WordAt m0.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8 ∧
      ∀ q, InRange (gotAddr l) 8 q → Far σ0 m0 q ∧ ¬s.Frm S m0 q := by
  obtain ⟨hw, hn, ho⟩ := h0.rt.2.2.1 l hl
  refine ⟨hw, hn, fun q hq => ?_⟩
  obtain ⟨i, hi, rfl⟩ := exists_off (b := (gotAddr l, 8)) hq
  exact ⟨⟨hw.1 i hi, ho i hi, fun b hb => h0.rt.2.2.2.1 b hb l hl i hi⟩, fun hs => (h0.stk _ hs).2 l hl i hi rfl⟩

/-- Each label region of the cuts. -/
theorem StartOk.lab (hs : s.Ok) (h0 : StartOk s rt S σ0 m0) : ∀ r ∈ s.labT, NoWrap (addrOf r.1) r.2 ∧
    ∀ q, InRange (addrOf r.1) r.2 q → Far σ0 m0 q ∧ ¬s.Frm S m0 q := fun r hr => by
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    exact (h0.got (hs.got l hl)).2
  · exact h0.rod r hr

/-- The stack below region 0, by address, as a callee entered at its base has it. -/
theorem StartOk.sub (h0 : StartOk s rt S σ0 m0) (hS : Sr ≤ S) (hd : rspOf d = s.base m0) :
    (rspOf d - BitVec.ofNat 64 Sr).toNat = (s.base m0).toNat - Sr := by
  rw [hd, Fragment.sub_toNat (by have := h0.lowB; omega)]

theorem scratch_stk (hs : s.Ok) (h0 : StartOk s rt S σ0 m0) (hS : Sr ≤ S) (hd : rspOf d = s.base m0)
    {q : BitVec 64} (hq : scratchRet d Sr q) : s.Stk S m0 q := by
  have h1 := h0.lowB
  have h2 := h0.top
  have h3 := hs.size
  have hsub := h0.sub hS hd
  unfold scratchRet at hq
  rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub]; omega), hsub] at hq
  exact ⟨⟨by omega, by omega⟩, .inl (by omega)⟩

theorem scratch_low (hs : s.Ok) (h0 : StartOk s rt S σ0 m0) (hS : Sr ≤ S) (hd : rspOf d = s.base m0)
    {q : BitVec 64} (hq : scratch d Sr q) : s.Stk S m0 q ∧ q.toNat < (s.base m0).toNat := by
  have h1 := h0.lowB
  have h2 := h0.top
  have h3 := hs.size
  have hsub := h0.sub hS hd
  unfold scratch at hq
  rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub]; omega), hsub] at hq
  exact ⟨⟨⟨by omega, by omega⟩, .inl (by omega)⟩, by omega⟩

/-- **The stack of a call** from `d` with `Sr` bytes: the callee's own bytes are ones that the code may write, and they
and the return address lie in the frame. -/
structure CallAt (s : Site) (S Sr : Nat) (m0 d : MachineData) : Prop where
  low : Sr ≤ (rspOf d).toNat
  top : (rspOf d).toNat + 8 ≤ 2 ^ 64
  own : ∀ q, scratch d Sr q → s.Stk S m0 q
  frm : ∀ q, scratchRet d Sr q → s.Frm S m0 q

/-- A call through the return slot of region 0. -/
theorem CallAt.of_base (hs : s.Ok) (h0 : StartOk s rt S σ0 m0) (hS : Sr ≤ S) (hd : rspOf d = s.base m0) :
    CallAt s S Sr m0 d := by
  have h1 := h0.lowB
  have h2 := h0.top
  have h3 := hs.size
  exact ⟨by rw [hd]; omega, by rw [hd]; omega, fun q hq => (scratch_low hs h0 hS hd hq).1,
    fun q hq => (scratch_stk hs h0 hS hd hq).1⟩

/-- **The runtime's precondition at a call** with `Sr` bytes of stack. -/
theorem Run.pre (h0 : StartOk s rt S σ0 m0) (h : Run s rt S σ0 m0 old new txt σ d) (hc : CallAt s S Sr m0 d) :
    RtPre rt Sr σ d := by
  have h1 := hc.low
  have h2 := hc.top
  refine ⟨⟨h1, h2, fun i hi => ?_⟩, h.heap.rtAt.1, h.heap.rtAt.2.1,
    fun q hq => (h.far (h0.stk q (hc.frm q hq)).1).2.1, h.heap.rtAt.2.2,
    fun l hl i hi hq => (h0.stk _ (hc.frm _ hq)).2 l hl i hi rfl⟩
  refine (h.far (h0.stk _ (hc.frm _ (?_ : scratchRet d Sr _))).1).1
  unfold scratchRet InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- A live block is off the stack of a call. -/
theorem Run.off_stack (h0 : StartOk s rt S σ0 m0) (h : Run s rt S σ0 m0 old new txt σ d)
    (hc : CallAt s S Sr m0 d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live) {i : Nat} (hi : i < b.2) :
    ¬scratchRet d Sr (b.1 + BitVec.ofNat 64 i) := fun hq =>
  (h.far (h0.stk _ (hc.frm _ hq)).1).2.2 b hb (inRange_lt hi)

/-- **What a callee may change**: the runtime's memory, its stack, the blocks `bs` that it takes, unmapped bytes, and
the caller's bytes `W`. -/
def CallCh (σ : RtState) (Sr : Nat) (bs : List (BitVec 64 × Nat)) (W : BitVec 64 → Prop) (d : MachineData)
    (q : BitVec 64) : Prop :=
  σ.own q ∨ scratch d Sr q ∨ InRegions bs q ∨ W q ∨ (d.dmem.get? q).isNone

/-- **`malloc`**, or a function with its contract: null, or a new block. -/
theorem Run.malloc (h0 : StartOk s rt S σ0 m0) (h : Run s rt S σ0 m0 old new txt σ d)
    (hc : CallAt s S Sr m0 d) {p : BitVec 64} {n : Nat} {al : BitVec 64 → Prop} (hn : 0 < n)
    (hp : Allocated rt Sr σ σ' d d' p n al) (hdf : d'.df = false) :
    SameOutside d.dmem d'.dmem (CallCh σ Sr [] (fun _ => False) d) ∧
      (p = 0 ∧ Run s rt S σ0 m0 old new txt σ' d' ∨
        p ≠ 0 ∧ al p ∧ (∀ b ∈ new, b ≠ (p, n)) ∧ Run s rt S σ0 m0 old ((p, n) :: new) txt σ' d') := by
  refine ⟨hp.1.2.2.2.1.mono fun q hq => ?_, ?_⟩
  · rcases hq with hq | hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact hq.elim
    · exact .inr (.inr (.inr (.inr hq)))
  · refine (h.heap.malloc (h.stOk h0) hn hp fun q hq => hc.own _ hq).imp
      (fun ⟨h1, h2⟩ => ⟨h1, h2, h.taken, h.hole.trans hp.2.2, hdf⟩)
      fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, fun b hb he => ?_, h3, h.taken, h.hole.trans hp.2.2, hdf⟩
    rcases hp.2.1 with ⟨h', -⟩ | ⟨-, hh, -, -⟩
    · exact h1 h'
    · subst he
      have := h.heap.blk hb (inRange_lt hn)
      rcases (hh.2.2 0 hn).1 with hx | hx | hx
      · exact this.2 hx
      · exact not_none_of_some this.1 hx
      · exact hx

/-- `free`'s precondition for a live block. -/
theorem Run.freePre (h0 : StartOk s rt S σ0 m0) (h : Run s rt S σ0 m0 old new txt σ d)
    (hc : CallAt s S Sr m0 d) {b : BitVec 64 × Nat} (hr : reg d .rdi = b.1) (hb : b ∈ σ.live) :
    FreePre rt Sr σ b.2 d := by
  have hl := h.heap.rtAt.2.1.2.2 b hb
  refine ⟨h.pre h0 hc, .inr ?_⟩
  rw [hr]
  exact ⟨hb, hl.1, hl.2.1, fun i hi => h.off_stack h0 hc hb hi⟩

/-- What `free`'s contract says of a block that is not null. -/
theorem free_post {b : BitVec 64 × Nat} (hr : reg d .rdi = b.1) (hb : b.1 ≠ 0) (hp : FreePost rt Sr σ b.2 d d') :
    ∃ σ', RtPostRel rt Sr σ σ' (InRange b.1 b.2) (InRange b.1 b.2) d d' ∧ σ'.live = σ.live.erase b ∧
      HoleKept d d' := by
  obtain ⟨σ', h, hh⟩ := hp
  rw [hr] at h
  rcases h with ⟨h1, -⟩ | ⟨-, h1, h2⟩
  · exact absurd h1 hb
  · exact ⟨σ', h1, h2, hh⟩

/-- `free`'s change of memory. -/
theorem free_ch {b : BitVec 64 × Nat} (hp : RtPostRel rt Sr σ σ' (InRange b.1 b.2) (InRange b.1 b.2) d d') :
    SameOutside d.dmem d'.dmem (CallCh σ Sr [b] (fun _ => False) d) := hp.2.2.2.1.mono fun q hq => by
  rcases hq with hq | hq | hq | hq
  · exact .inl hq
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inl ⟨b, List.mem_singleton_self _, hq⟩))
  · exact .inr (.inr (.inr (.inr hq)))

/-- **`free` of a block that was live at the start.** -/
theorem Run.take (h0 : StartOk s rt S σ0 m0) (h : Run s rt S σ0 m0 old new txt σ d)
    (hc : CallAt s S Sr m0 d) {b : BitVec 64 × Nat} (hb : b ∈ σ0.live) (hbo : b ∉ old)
    (hr : reg d .rdi = b.1) (hp : FreePost rt Sr σ b.2 d d') (hdf : d'.df = false) :
    SameOutside d.dmem d'.dmem (CallCh σ Sr [b] (fun _ => False) d) ∧
      ∃ σ', Run s rt S σ0 m0 (b :: old) new txt σ' d' := by
  have hlv : b ∈ σ.live := (h.heap.live b).mpr (.inl ⟨hb, hbo⟩)
  obtain ⟨σ', h1, h2, h3⟩ := free_post hr (h.heap.rtAt.2.1.2.2 b hlv).2.2.1 hp
  exact ⟨free_ch h1, σ', h.heap.take (h.stOk h0) hb hbo h1 h2 fun q hq => hc.own _ hq,
    fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hb) (h.taken x), h.hole.trans h3, hdf⟩

/-- **`free` of a new block.** -/
theorem Run.free (h0 : StartOk s rt S σ0 m0) (h : Run s rt S σ0 m0 old new txt σ d)
    (hc : CallAt s S Sr m0 d) {b : BitVec 64 × Nat} (hb : b ∈ new) (hr : reg d .rdi = b.1)
    (hp : FreePost rt Sr σ b.2 d d') (hdf : d'.df = false) {new' : List (BitVec 64 × Nat)}
    (hnew : ∀ x, x ∈ new' ↔ x ∈ new ∧ x ≠ b) (ht : ∀ t ∈ txt', t ∈ txt ∧ ∃ x ∈ new', TxtIn t x) :
    SameOutside d.dmem d'.dmem (CallCh σ Sr [b] (fun _ => False) d) ∧
      ∃ σ', Run s rt S σ0 m0 old new' txt' σ' d' := by
  have hlv := h.heap.mem_live hb
  obtain ⟨σ', h1, h2, h3⟩ := free_post hr (h.heap.rtAt.2.1.2.2 b hlv).2.2.1 hp
  exact ⟨free_ch h1, σ', h.heap.free (h.stOk h0) hb h1 h2 (fun q hq => hc.own _ hq) hnew ht,
    h.taken, h.hole.trans h3, hdf⟩

/-- **The code's own writes**, in the frame and in new blocks. -/
theorem Run.write (h0 : StartOk s rt S σ0 m0) (h : Run s rt S σ0 m0 old new txt σ d) {W : BitVec 64 → Prop}
    (hso : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    (hW : ∀ q, W q → s.Stk S m0 q ∨ ∃ b ∈ new, InRange b.1 b.2 q)
    (ht : ∀ t ∈ txt', (t ∈ txt ∧ ∀ i < t.2.length, ¬W (t.1 + BitVec.ofNat 64 i)) ∨
      (∃ b ∈ new, TxtIn t b) ∧ BytesAt d'.dmem t.1 t.2) : Run s rt S σ0 m0 old new txt' σ d' := by
  refine ⟨h.heap.write (h.stOk h0) hso hk hW ht, h.taken, h.hole.trans (HoleKept.of_sameOutside hso fun q hq => ?_),
    hdf.trans h.df⟩
  rcases hW q hq with hq | ⟨b, hb, hq⟩
  · exact (h.far (h0.stk q hq.1).1).1
  · exact (h.heap.blk hb hq).1

/-- The blocks and the strings count as sets. -/
theorem Run.congr (h : Run s rt S σ0 m0 old new txt σ d) {new' : List (BitVec 64 × Nat)}
    (hn : ∀ b, b ∈ new' ↔ b ∈ new) (ht : ∀ t ∈ txt', t ∈ txt) : Run s rt S σ0 m0 old new' txt' σ d where
  heap := {
    rtAt := h.heap.rtAt
    thr := h.heap.thr
    kept := h.heap.kept
    same := h.heap.same
    own := h.heap.own
    live := fun b => by rw [hn]; exact h.heap.live b
    base := fun b hb => h.heap.base b ((hn b).mp hb)
    fresh := fun b hb => h.heap.fresh b ((hn b).mp hb)
    txt := fun t ht' => (h.heap.txt t (ht t ht')).imp_left fun ⟨b, hb, h'⟩ => ⟨b, (hn b).mpr hb, h'⟩ }
  taken := h.taken
  hole := h.hole
  df := h.df

/-- A string in a new block has no byte of the stack. -/
theorem Run.txt_stk (h0 : StartOk s rt S σ0 m0) (h : Run s rt S σ0 m0 old new txt σ d) {t : BitVec 64 × List UInt8}
    (ht : t ∈ txt) {i : Nat} (hi : i < t.2.length) : ¬s.Stk S m0 (t.1 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨b, hb, hin⟩, -⟩ := h.heap.txt t ht
  exact h.heap.st_off (h.stOk h0) hb (hin.byte hi)

/-- **The heap across a function that takes blocks of the caller and gives others**: `bs` are taken, `bs'` given. `W`
are the caller's own bytes that it writes. The new blocks are made of what the runtime may hand out then, or of `bs`. -/
theorem Run.swap (h0 : StartOk s rt S σ0 m0) (h : Run s rt S σ0 m0 old new txt σ d)
    (hc : CallAt s S Sr m0 d) {bs new' : List (BitVec 64 × Nat)} {W G Gr : BitVec 64 → Prop}
    (hp : RtPostRel rt Sr σ σ' G Gr d d') (hG : ∀ q, G q → InRegions bs q ∨ W q) (hGr : ∀ q, Gr q → InRegions bs q)
    (hW : ∀ q, W q → s.Stk S m0 q) (hWo : ∀ q, W q → ¬σ'.own q) (hbs : ∀ b ∈ bs, b ∈ new)
    (hlive : ∀ b, b ∈ σ'.live ↔ (b ∈ σ.live ∧ b ∉ new) ∨ b ∈ new')
    (hnew : ∀ b ∈ new', b ∈ new ∨ ((∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.dmem.get? q).isNone ∨ InRegions bs q) ∧
      0 < b.2))
    (hhole : HoleKept d d') (hdf : d'.df = false)
    (ht : ∀ t ∈ txt', (∃ b ∈ new', TxtIn t b) ∧ ((t ∈ txt ∧ ∀ i < t.2.length, ¬InRegions bs (t.1 + BitVec.ofNat 64 i)) ∨
      BytesAt d'.dmem t.1 t.2)) :
    SameOutside d.dmem d'.dmem (CallCh σ Sr bs W d) ∧ Run s rt S σ0 m0 old new' txt' σ' d' := by
  have hbase : ∀ q, InRegions bs q → HeapBase σ0 m0 old q := fun q ⟨b, hb, hq⟩ => h.heap.base b (hbs b hb) q hq
  have hnb : ∀ b ∈ new', ∀ q, InRange b.1 b.2 q → HeapBase σ0 m0 old q := fun b hb q hq => by
    rcases hnew b hb with hn | ⟨hn, -⟩
    · exact h.heap.base b hn q hq
    · rcases hn q hq with hx | hx | hx
      · exact h.heap.own q hx
      · exact h.heap.none hx
      · exact hbase q hx
  refine ⟨hp.2.2.2.1.mono fun q hq => ?_, h.heap.call hp (fun _ hb => hb) (fun q hq => hc.own _ hq)
    (fun q hq => (hG q hq).imp (hbase q) (hW q)) (fun q hq => hbase q (hGr q hq))
    (fun q hq ho => (hG q hq).elim (hbase q) fun hw => absurd ho (hWo q hw)) (fun b => ?_) hnb (fun b hb => ?_)
    (fun t ht' => ?_), h.taken, h.hole.trans hhole, hdf⟩
  · rcases hq with hq | hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr ((hG q hq).elim .inl fun hw => .inr (.inl hw)))
    · exact .inr (.inr (.inr (.inr hq)))
  · rw [hlive, h.heap.live b]
    have hf := h.heap.fresh b
    constructor
    · rintro (⟨h1 | h1, h2⟩ | h1)
      · exact .inl h1
      · exact absurd h1 h2
      · exact .inr h1
    · rintro (h1 | h1)
      · exact .inl ⟨.inl h1, fun hn => hf hn h1⟩
      · exact .inr h1
  · rcases hnew b hb with hn | ⟨hn, h1⟩
    · exact h.heap.fresh b hn
    · intro hc
      have hlv := (h.heap.live b).mpr (.inl hc)
      rcases hn b.1 (by unfold InRange; simpa using h1) with hx | hx | ⟨b', hb', hx⟩
      · exact h.heap.rtAt.2.1.1 b hlv 0 h1 (by simpa using hx)
      · have := (h.heap.rtAt.2.1.2.2 b hlv).1 0 h1
        rw [BitVec.add_zero] at this
        exact not_none_of_some this hx
      · have hn' := hbs b' hb'
        have hne : b ≠ b' := fun he => h.heap.fresh b' hn' (he ▸ hc)
        exact h.heap.off_block hlv (h.heap.mem_live hn') hne (by unfold InRange; simpa using h1) hx
  · obtain ⟨hb, ht'' | ht''⟩ := ht t ht'
    · exact ⟨hb, .inl ⟨ht''.1, fun i hi => ⟨fun hq => h.txt_stk h0 ht''.1 hi (hc.own _ hq),
        fun hq => (hG _ hq).elim (ht''.2 i hi) fun hw => h.txt_stk h0 ht''.1 hi (hW _ hw)⟩⟩⟩
    · exact ⟨hb, .inr ht''⟩

omit [Kraken.Labels] in
/-- The live blocks are pairwise different. -/
theorem live_nodup {σ : RtState} {d : DataMem} (h : LiveApart σ d) : σ.live.Nodup :=
  h.2.1.imp_of_mem fun {a b} ha _ hap he => by
    subst he
    have := (h.2.2 a ha).2.2.2.2.1
    unfold Apart at hap
    omega

omit [Kraken.Labels] in
/-- Two different live blocks are apart. -/
theorem live_apart {σ : RtState} {d : DataMem} (h : LiveApart σ d) {a b : BitVec 64 × Nat} (ha : a ∈ σ.live)
    (hb : b ∈ σ.live) (hne : a ≠ b) : Apart a.1 a.2 b.1 b.2 :=
  by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hp := List.pairwise_iff_getElem.mp h.2.1
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact hp i j hi hj hij
  · exact absurd rfl hne
  · exact (hp j i hj hi hij).symm

/-- **The heap across a function that takes the blocks `bs` back**, for good. -/
theorem Run.release (h0 : StartOk s rt S σ0 m0) (h : Run s rt S σ0 m0 old new txt σ d) (hc : CallAt s S Sr m0 d)
    {bs new' : List (BitVec 64 × Nat)} (hp : RtPostRel rt Sr σ σ' (InRegions bs) (InRegions bs) d d')
    (hperm : σ.live.Perm (bs ++ σ'.live)) (hhole : HoleKept d d') (hdf : d'.df = false)
    (hnew : ∀ b, b ∈ new ↔ b ∈ bs ∨ b ∈ new') (hdj : ∀ b ∈ bs, b ∉ new')
    (ht : ∀ t ∈ txt', t ∈ txt ∧ ∃ x ∈ new', TxtIn t x) :
    SameOutside d.dmem d'.dmem (CallCh σ Sr bs (fun _ => False) d) ∧ Run s rt S σ0 m0 old new' txt' σ' d' := by
  have hnd := List.nodup_append.mp (hperm.nodup_iff.mp (live_nodup h.heap.rtAt.2.1))
  have hmem : ∀ b, b ∈ σ.live ↔ b ∈ bs ∨ b ∈ σ'.live := fun b => by rw [hperm.mem_iff, List.mem_append]
  refine h.swap h0 hc hp (fun _ hq => .inl hq) (fun _ hq => hq) (fun _ hq => hq.elim) (fun _ hq => hq.elim)
    (fun b hb => (hnew b).mpr (.inl hb)) (fun b => ?_) (fun b hb => .inl ((hnew b).mpr (.inr hb))) hhole hdf
    fun t ht' => ?_
  · constructor
    · intro hb
      rcases Classical.em (b ∈ new) with hn | hn
      · exact .inr (((hnew b).mp hn).resolve_left fun hx => hnd.2.2 b hx b hb rfl)
      · exact .inl ⟨(hmem b).mpr (.inr hb), hn⟩
    · rintro (⟨h1, h2⟩ | h1)
      · exact ((hmem b).mp h1).resolve_left fun hx => h2 ((hnew b).mpr (.inl hx))
      · exact ((hmem b).mp (h.heap.mem_live ((hnew b).mpr (.inr h1)))).resolve_left fun hx => hdj b hx h1
  · obtain ⟨h1, x, hx, hin⟩ := ht t ht'
    refine ⟨⟨x, hx, hin⟩, .inl ⟨h1, fun i hi ⟨y, hy, hq⟩ => ?_⟩⟩
    exact h.heap.off_block (h.heap.mem_live ((hnew x).mpr (.inr hx))) (h.heap.mem_live ((hnew y).mpr (.inl hy)))
      (fun he => hdj y hy (he ▸ hx)) (hin.byte hi) hq

/-- **The end of a function** that took the blocks `old` and holds none. Its frame is its own stack. -/
theorem Run.finish (h0 : StartOk s rt S σ0 m0) (h : Run s rt S σ0 m0 old [] txt σ d) (h8 : 8 ≤ s.fsz)
    (hdirt : ∀ r ∈ s.dirt, r.2 ≤ s.fsz) (hnd : old.Nodup)
    (hsv : ∀ r, calleeSaved r = true → d.regs.get64 r = m0.regs.get64 r) :
    RtPostRel rt (S + s.fsz) σ0 σ (InRegions old) (InRegions old) m0 d ∧ σ0.live.Perm (old ++ σ.live) := by
  have h1 := h0.low
  have h2 := h0.base_toNat
  have hl : ∀ b, b ∈ σ.live ↔ b ∈ σ0.live ∧ b ∉ old := fun b => by
    rw [h.heap.live b]
    simp
  refine ⟨⟨⟨hsv, h.heap.kept⟩, h.heap.rtAt.1, h.heap.rtAt.2.1, h.heap.same.mono fun q hq => ?_, fun q hq => ?_,
    h.heap.rtAt.2.2, h.heap.thr⟩, ?_⟩
  · rcases hq with (hq | hq | hq) | hq
    · exact .inl hq
    · exact .inr (.inr (.inr hq))
    · exact .inr (.inr (.inl hq))
    · refine .inr (.inl ?_)
      have hsub : (rspOf m0 - BitVec.ofNat 64 (S + s.fsz)).toNat = (rspOf m0).toNat - (S + s.fsz) :=
        Fragment.sub_toNat h1
      have := (rspOf m0).isLt
      unfold scratch
      rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub]; omega), hsub]
      obtain ⟨⟨h3, -⟩, h4 | ⟨r, hr, -, h4⟩⟩ := hq
      · omega
      · have := hdirt r hr
        omega
  · rcases h.heap.own q hq with hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr hq)
  · refine (List.perm_ext_iff_of_nodup (live_nodup h0.rt.2.1) (List.nodup_append.mpr
      ⟨hnd, live_nodup h.heap.rtAt.2.1, fun a ha b hb he => ((hl b).mp hb).2 (he ▸ ha)⟩)).mpr fun b => ?_
    rw [List.mem_append, hl]
    constructor
    · intro hb
      exact (Classical.em (b ∈ old)).imp id fun hn => ⟨hb, hn⟩
    · rintro (hb | hb)
      · exact h.taken b hb
      · exact hb.1

/-- **A byte of a live block that no taken block has** is not changed. -/
theorem Run.blk_off (h0 : StartOk s rt S σ0 m0) (h : Run s rt S σ0 m0 old new txt σ d)
    (hc : CallAt s S Sr m0 d) {bs : List (BitVec 64 × Nat)} {W : BitVec 64 → Prop} (hW : ∀ q, W q → s.Stk S m0 q)
    (hbs : ∀ b ∈ bs, b ∈ σ.live) {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (hnb : b ∉ bs) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : ¬CallCh σ Sr bs W d q := by
  obtain ⟨i, hi, rfl⟩ := exists_off hq
  rintro (hx | hx | ⟨b', hb', hx⟩ | hx | hx)
  · exact h.heap.rtAt.2.1.1 b hb i hi hx
  · exact (h.far (h0.stk _ (hc.own _ hx).1).1).2.2 b hb hq
  · exact h.heap.off_block hb (hbs b' hb') (fun he => hnb (he ▸ hb')) hq hx
  · exact (h.far (h0.stk _ (hW _ hx).1).1).2.2 b hb hq
  · exact not_none_of_some ((h.heap.rtAt.2.1.2.2 b hb).1 i hi) hx

end

/-! ## Regions in blocks -/

/-- The range `n` bytes from `b` lies in a live block. -/
def InLive (σ : RtState) (b : BitVec 64) (n : Nat) : Prop :=
  0 < n ∧ ∃ x ∈ σ.live, ∃ o, b = x.1 + BitVec.ofNat 64 o ∧ o + n ≤ x.2

/-- The range `n` bytes from `b` is the caller's data: neither the runtime's nor in a live block, and off the stack. -/
def Data (s : Site) (S : Nat) (σ0 : RtState) (m0 : MachineData) (b : BitVec 64) (n : Nat) : Prop :=
  0 < n ∧ NoWrap b n ∧ ∀ q, InRange b n q → Far σ0 m0 q ∧ ¬s.Frm S m0 q

/-- **The regions `rs` of a cut**, past the common ones: each lies in a live block, or is the caller's data and
read-only (`ro` are the read-only regions). They are pairwise apart. -/
structure Pieces (s : Site) (S : Nat) (σ0 : RtState) (m0 : MachineData) (σ : RtState) (g : Nat → BitVec 64)
    (rs : List (Nat × Nat)) (ro : List Nat) : Prop where
  ok : ∀ i r, rs[i]? = some r → InLive σ (g r.1) r.2 ∨ Data s S σ0 m0 (g r.1) r.2 ∧ s.n0 + i ∈ ro
  apart : rs.Pairwise fun r r' => Apart (g r.1) r.2 (g r'.1) r'.2

theorem Pieces.nil {s : Site} {S : Nat} {σ0 σ : RtState} {m0 : MachineData} {g : Nat → BitVec 64} {ro : List Nat} :
    Pieces s S σ0 m0 σ g [] ro := ⟨fun _ _ h => (by simp at h), .nil⟩

theorem Pieces.one {s : Site} {S : Nat} {σ0 σ : RtState} {m0 : MachineData} {g : Nat → BitVec 64} {ro : List Nat}
    {r : Nat × Nat} (h : InLive σ (g r.1) r.2) : Pieces s S σ0 m0 σ g [r] ro :=
  ⟨fun i r' h' => by
    rcases i with _ | i
    · cases h'
      exact .inl h
    · simp at h', List.pairwise_singleton _ _⟩

section
variable [Kraken.Labels] {s : Site} {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 d : MachineData}
  {old new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)}

/-- **Regions in different live blocks**: `F` gives each region its block. -/
theorem Pieces.of_blocks (hla : LiveApart σ d.dmem) {g : Nat → BitVec 64} {ro : List Nat}
    {F : List ((Nat × Nat) × (BitVec 64 × Nat))}
    (h : ∀ p ∈ F, p.2 ∈ σ.live ∧ 0 < p.1.2 ∧ ∃ o, g p.1.1 = p.2.1 + BitVec.ofNat 64 o ∧ o + p.1.2 ≤ p.2.2)
    (hd : (F.map (·.2)).Nodup) : Pieces s S σ0 m0 σ g (F.map (·.1)) ro := by
  refine ⟨fun i r hr => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hr)
    obtain ⟨h1, h2, o, h3, h4⟩ := h p hp
    exact .inl ⟨h2, p.2, h1, o, h3, h4⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_map.mp hd).imp_of_mem fun {a b} ha hb hne => ?_
    obtain ⟨a1, a2, o, a3, a4⟩ := h a ha
    obtain ⟨b1, b2, u, b3, b4⟩ := h b hb
    have hap := live_apart hla a1 b1 hne
    have na := (hla.2.2 _ a1).2.1
    have nb := (hla.2.2 _ b1).2.1
    unfold NoWrap at na nb
    unfold Apart at hap ⊢
    rw [a3, b3, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega

theorem InLive.facts (h : Run s rt S σ0 m0 old new txt σ d) {b : BitVec 64} {n : Nat} (hb : InLive σ b n) :
    Mapped d.dmem b n ∧ NoWrap b n ∧ ∀ i < n, ∃ x ∈ σ.live, InRange x.1 x.2 (b + BitVec.ofNat 64 i) := by
  obtain ⟨-, x, hx, o, rfl, ho⟩ := hb
  have hm := h.heap.rtAt.2.1.2.2 x hx
  have hin : ∀ i < n, InRange x.1 x.2 (x.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt (by omega)
  refine ⟨fun i hi => ?_, ?_, fun i hi => ⟨x, hx, hin i hi⟩⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm.1 _ (by omega)
  · have := hm.2.1
    unfold NoWrap at this ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

/-- A range of bytes that are in no live block is apart from a live block's. -/
theorem InLive.apart (h : Run s rt S σ0 m0 old new txt σ d) {b a : BitVec 64} {n k : Nat} (hb : InLive σ b n)
    (hk : 0 < k) (hnw : NoWrap a k) (ha : ∀ q, InRange a k q → ∀ x ∈ σ.live, ¬InRange x.1 x.2 q) :
    Apart b n a k := by
  obtain ⟨h1, h2, h3⟩ := hb.facts h
  refine Fragment.apart_of_disjoint hb.1 hk h2 hnw fun p hp hq => ?_
  obtain ⟨i, hi, rfl⟩ := exists_off (b := (b, n)) hp
  obtain ⟨x, hx, hin⟩ := h3 i hi
  exact ha _ hq x hx hin

end

/-! ## Loads -/

/-- A word is its bytes. -/
theorem eq_of_byteOf {x y : BitVec 64} (h : ∀ i < 8, byteOf x i = byteOf y i) : x = y := by
  have hx := ofBytes_byteOf x 0 8
  have hy := ofBytes_byteOf y 0 8
  rw [List.map_congr_left (g := fun i => byteOf y (0 + i)) fun i hi => by
    rw [Nat.zero_add]; exact h i (List.mem_range.mp hi), hy] at hx
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one] at hx
  have h1 := x.isLt
  have h2 := y.isLt
  apply BitVec.eq_of_toNat_eq
  omega

/-- **A word that a walk loads** from a region is the word there. -/
theorem load_eq {env : Env} {r o n : Nat} {b v : BitVec 64} (hb : env.regions[r]? = some (b, n))
    (h : ∀ i < 8, env.mem0.get? (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = some (byteOf v i)) :
    env.load r o 8 = v := by
  refine eq_of_byteOf fun i hi => ?_
  rw [byteOf_load hi (Nat.le_refl 8), Env.base_eq hb, BitVec.ofNat_add, ← BitVec.add_assoc, h i hi]
  rfl

/-- A comparison with a number. -/
theorem eval_eq [Kraken.Labels] {env : Env} {a : Sym} {n : Nat} :
    (SBool.cmp .eq .W64 a (.lit n)).eval env = decide (a.eval env = BitVec.ofNat 64 n) := by
  show (low .W64 (a.eval env) == low .W64 (BitVec.ofNat 64 n)) = _
  rw [low_W64, low_W64]
  rfl

/-- The conditions of a leaf hold. -/
theorem condsOk_mem [Kraken.Labels] {env : Env} : ∀ {cs : List (SBool × Bool)}, CondsOk env cs → ∀ {c}, c ∈ cs →
    c.1.eval env = c.2
  | _ :: _, h, _, hc => (List.mem_cons.mp hc).elim (fun e => e ▸ h.1) fun hc => condsOk_mem h.2 hc

/-! ## Walks and calls -/

section
variable [Host] {s : Site} {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 σ σ' : RtState} {m0 : MachineData}
  {old new : List (BitVec 64 × Nat)} {txt txt' : List (BitVec 64 × List UInt8)} {A B : Cut2}
  {old' new' : List (BitVec 64 × Nat)} {rsA rsB : List (Nat × Nat)} {g : Nat → BitVec 64}
  {st st' : MachineState} {Sy : SState}

/-- **A walk from a cut, its leaves all at once.** The leaves that took a branch of `bad` do not occur. -/
theorem AtC.cases {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : NativeRustcX64.Placed code k)
    (hA : AtC s k m0 A g st) {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk (A.envAt k g st.data) k) (bad : List (SBool × Bool))
    (hbad : ∀ c ∈ bad, c.1.eval (A.envAt k g st.data) ≠ c.2) {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, (∀ c ∈ bad, c ∉ lf.conds) → ∀ st', lf.Holds (A.envAt k g st.data) k st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  walk_cases hp hw hA.wf hret hA.pc hA.m fun lf hlf st' h => cont lf hlf (fun c hc hm =>
    hbad c hc (condsOk_mem h.2.1 hm)) st' h

/-- Every call of a leaf returns to `r`. -/
def retsOk (lv : List Leaf) (r : Nat) : Bool := lv.all fun lf => match lf.stop with
  | .call _ i => i == r
  | .callAt _ i => i == r
  | _ => true

theorem retsOk_ret {lv : List Leaf} {c : Cut2} {d : MachineData} (h : retsOk lv c.ret = true) :
    ∀ lf ∈ lv, lf.stop.RetOk (c.envAt k g d) k := fun lf hlf => by
  have := List.all_eq_true.mp h lf hlf
  unfold Stop.RetOk
  split <;> simp_all <;> rfl

/-- The common ghosts have their values. -/
structure Stat (s : Site) (m0 : MachineData) (g : Nat → BitVec 64) : Prop where
  base : g 17 = s.base m0
  labs : ∀ x ∈ s.labT.zipIdx, g (18 + x.2) = addrOf x.1.1

theorem AtC.stat (hs : s.Ok) (hA : AtC s k m0 A g st) (hAc : s.IsCut A rsA) : Stat s m0 g := by
  refine ⟨hA.fixed.base_eq, fun x hx => ?_⟩
  have h1 := hA.m.labels x.1.1 (x.2 + 1) (by show A.labels.lookup _ = _; rw [hAc.labels]; exact hs.labs x hx)
  have h2 : (A.regions g)[x.2 + 1]? = some (g (18 + x.2), x.1.2) := by
    rw [Cut.regions_get, hAc.rs]
    obtain ⟨⟨l, n⟩, i⟩ := x
    have hi := List.mem_zipIdx_iff_getElem?.mp hx
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    simp only at hi hlt ⊢
    rw [List.getElem?_append_left (by simp [Site.rsS]; omega)]
    simp [Site.rsS, hi]
  rw [Env.base_eq (env := A.envAt k g st.data) h2] at h1
  exact h1

/-- **A common region**: the frame, or a label's. -/
theorem Stat.region (h : Stat s m0 g) {rs : List (Nat × Nat)} {c : Cut2} (hc : c.rs = s.rsS ++ rs) {r : Nat}
    {b : BitVec 64} {n : Nat} (hr : r < s.n0) (hb : (c.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = s.base m0 ∧ n = s.size) ∨ 0 < r ∧ ∃ x ∈ s.labT, b = addrOf x.1 ∧ n = x.2 := by
  rw [Cut.regions_get, hc, List.getElem?_append_left (by simpa [Site.rsS, Site.n0] using hr)] at hb
  cases r with
  | zero =>
    simp only [Site.rsS, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    exact .inl ⟨rfl, by rw [← hb.1, h.base], hb.2.symm⟩
  | succ r =>
    simp only [Site.rsS, List.getElem?_cons_succ, List.getElem?_map, Option.map_map] at hb
    rw [Option.map_eq_some_iff] at hb
    obtain ⟨x, hx, he⟩ := hb
    simp only [Function.comp_apply, Prod.mk.injEq] at he
    have hx' := List.mem_of_getElem? hx
    refine .inr ⟨Nat.succ_pos r, x.1, ?_, by rw [← he.1, h.labs x hx'], he.2.symm⟩
    exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx')

omit [Host] in
/-- A region past the common ones is one of the cut's own. -/
theorem own_region {rs : List (Nat × Nat)} {c : Cut2} (hc : c.rs = s.rsS ++ rs) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : s.n0 ≤ r) (hb : (c.regions g)[r]? = some (b, n)) : ∃ v, rs[r - s.n0]? = some (v, n) ∧ b = g v := by
  have hl : s.rsS.length = s.n0 := by simp [Site.rsS, Site.n0]
  rw [Cut.regions_get, hc, List.getElem?_append_right (by omega), hl, Option.map_eq_some_iff] at hb
  obtain ⟨⟨v, n'⟩, h1, h2⟩ := hb
  cases h2
  exact ⟨v, h1, rfl⟩

/-- **The regions of a cut are new at every edge**: they lie in live blocks, apart from the common ones. -/
theorem Pieces.fresh (hs : s.Ok) (h0 : StartOk s rt S σ0 m0) {d : MachineData} (h : Run s rt S σ0 m0 old new txt σ d)
    (hst : Stat s m0 g) (hBc : s.IsCut B rsB) (hsz : ∀ x ∈ s.labT, 0 < x.2)
    (hp : Pieces s S σ0 m0 σ g rsB B.ro) :
    Fresh2 m0 d (fun _ => True) B g s.n0 := by
  intro r hr b n hb
  obtain ⟨v, hv, rfl⟩ := own_region hBc.rs hr hb
  have hin := hp.ok _ _ hv
  have hmn : Mapped d.dmem (g v) n ∧ NoWrap (g v) n := by
    rcases hin with hin | ⟨⟨-, h1, h2⟩, -⟩
    · exact ⟨(hin.facts h).1, (hin.facts h).2.1⟩
    · exact ⟨fun i hi => (h.far (h2 _ (inRange_lt hi)).1).1, h1⟩
  refine ⟨hmn.1, hmn.2, fun r2 b2 n2 hne hb2 hro => ?_, fun hn => absurd ?_ hn, fun _ _ _ => .inl trivial⟩
  · rcases Nat.lt_or_ge r2 s.n0 with hr2 | hr2
    · have h3 := h0.top
      have h4 := hs.size
      rcases hst.region hBc.rs hr2 hb2 with ⟨-, rfl, rfl⟩ | ⟨hr0, x, hx, rfl, rfl⟩
      · have hnw : NoWrap (s.base m0) s.size := by unfold NoWrap; omega
        have hfrm : ∀ q, InRange (s.base m0) s.size q → s.Frm S m0 q := fun q hq => by
          rw [NativeRustcX64.Sym.inRange_iff hnw] at hq
          exact ⟨by omega, hq.2⟩
        rcases hin with hin | ⟨hin, -⟩
        · exact hin.apart h (by omega) hnw fun q hq y hy => (h.far (h0.stk q (hfrm q hq)).1).2.2 y hy
        · exact Fragment.apart_of_disjoint hin.1 (by omega) hin.2.1 hnw fun q hq hq' => (hin.2.2 q hq).2 (hfrm q hq')
      · have hl := h0.lab hs x hx
        rcases hin with hin | ⟨-, hin⟩
        · exact hin.apart h (hsz x hx) hl.1 fun q hq y hy => (h.far (hl.2 q hq).1).2.2 y hy
        · refine absurd hro (not_or.mpr ⟨fun hn => hn ?_, fun hn => hn (hBc.ro r2 hr0 hr2)⟩)
          rwa [show s.n0 + (r - s.n0) = r by omega] at hin
    · obtain ⟨v2, hv2, rfl⟩ := own_region hBc.rs hr2 hb2
      obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp hv
      obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.mp hv2
      rcases Nat.lt_or_ge (r - s.n0) (r2 - s.n0) with hlt | hge
      · have := List.pairwise_iff_getElem.mp hp.apart _ _ l1 l2 hlt
        rwa [e1, e2] at this
      · have := List.pairwise_iff_getElem.mp hp.apart _ _ l2 l1 (by omega)
        rw [e1, e2] at this
        exact this.symm
  · rw [hBc.born]
    exact List.mem_range.mpr (regions_lt hb)

/-- The regions of a cut are well formed. -/
theorem Pieces.wf (hs : s.Ok) (h0 : StartOk s rt S σ0 m0) {d : MachineData} (h : Run s rt S σ0 m0 old new txt σ d)
    (hst : Stat s m0 g) (hBc : s.IsCut B rsB) (hsz : ∀ x ∈ s.labT, 0 < x.2) (hp : Pieces s S σ0 m0 σ g rsB B.ro) :
    (B.envAt k g d).WFRo := by
  have hf := hp.fresh hs h0 h hst hBc hsz
  have h3 := h0.top
  have hbyte : ∀ i < s.size, s.Frm S m0 (s.base m0 + BitVec.ofNat 64 i) := fun i hi => by
    have : (s.base m0 + BitVec.ofNat 64 i).toNat = (s.base m0).toNat + i := toNat_add_ofNat _ _ (by omega)
    exact ⟨by omega, by omega⟩
  have hR : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.regions g)[r]? = some (b, n) → NoWrap b n ∧ Mapped d.dmem b n :=
    fun r b n hb => by
    rcases Nat.lt_or_ge r s.n0 with hr | hr
    · rcases hst.region hBc.rs hr hb with ⟨-, rfl, rfl⟩ | ⟨-, x, hx, rfl, rfl⟩
      · exact ⟨h3, fun i hi => (h.far (h0.stk _ (hbyte i hi)).1).1⟩
      · have hl := h0.lab hs x hx
        exact ⟨hl.1, fun i hi => (h.far (hl.2 _ (inRange_lt hi)).1).1⟩
    · exact ⟨(hf r hr b n hb).2.1, (hf r hr b n hb).1⟩
  refine ⟨fun r b n hb => (hR r b n hb).1, fun r b n hb => (hR r b n hb).2, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  have hro' : r ∉ B.ro := hro
  have hb1 : (B.regions g)[r]? = some (b, n) := hb
  have hb2 : (B.regions g)[r']? = some (b', n') := hb'
  rcases Nat.lt_or_ge r s.n0 with hr | hr
  · rcases hst.region hBc.rs hr hb1 with ⟨rfl, rfl, rfl⟩ | ⟨h1, -⟩
    · rcases Nat.lt_or_ge r' s.n0 with hr' | hr'
      · rcases hst.region hBc.rs hr' hb2 with ⟨rfl, -⟩ | ⟨-, x, hx, rfl, rfl⟩
        · exact absurd rfl hne
        · have hl := h0.lab hs x hx
          refine Fragment.apart_of_disjoint (by have := hs.size; omega) (hsz x hx) h3 hl.1 fun q hq hq' => ?_
          obtain ⟨i, hi, rfl⟩ := exists_off (b := (s.base m0, s.size)) hq
          exact (hl.2 _ hq').2 (hbyte i hi)
      · exact ((hf r' hr' b' n' hb2).2.2.1 0 _ _ hne hb1 (.inr hro')).symm
    · exact absurd (hBc.ro r h1 hr) hro'
  · exact (hf r hr b n hb1).2.2.1 r' b' n' hne.symm hb2 (.inl hro')

/-- The walk's writes `lim` in region 0 are the code's own. -/
theorem lim_stk (hs : s.Ok) (h0 : StartOk s rt S σ0 m0) (hst : Stat s m0 g) (hAc : s.IsCut A rsA) {d : MachineData}
    {lo hi : Nat} (hl : hi ≤ 8 ∨ ∃ r ∈ s.dirt, r.1 ≤ lo ∧ hi ≤ r.2) {b : BitVec 64} {sz : Nat}
    (hb : (A.envAt k g d).regions[0]? = some (b, sz)) {q : BitVec 64} (h1 : b.toNat + lo ≤ q.toNat)
    (h2 : q.toNat < b.toNat + hi) : s.Stk S m0 q := by
  have h0' : (A.regions g)[0]? = some (g 17, s.size) := by rw [Cut.regions_get, hAc.rs]; rfl
  have hb' : (A.regions g)[0]? = some (b, sz) := hb
  rw [h0'] at hb'
  cases hb'
  have := h0.lowB
  have := hs.size
  rw [hst.base] at h1 h2
  rcases hl with hl | ⟨r, hr, h3, h4⟩
  · exact ⟨⟨by omega, by omega⟩, .inl (by omega)⟩
  · have := hs.dirt r hr
    exact ⟨⟨by omega, by omega⟩, .inr ⟨r, hr, by omega, by omega⟩⟩

/-- The ranges `lim` are the code's own bytes of region 0. -/
def limOk (s : Site) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun p => p.1 == 0 && (decide (p.2.2 ≤ 8) || s.dirt.any fun r => decide (r.1 ≤ p.2.1) && decide (p.2.2 ≤ r.2))

theorem limOk_stk (hs : s.Ok) (h0 : StartOk s rt S σ0 m0) (hst : Stat s m0 g) (hAc : s.IsCut A rsA)
    {d : MachineData} {lim : List (Nat × Nat × Nat)} (hl : limOk s lim = true) {q : BitVec 64}
    (hq : InLim (A.envAt k g d) lim q) : s.Stk S m0 q := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := hq
  have := List.all_eq_true.mp hl p hp
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at this
  obtain ⟨hp0, hr⟩ := this
  rw [hp0] at hb
  exact lim_stk hs h0 hst hAc hr hb h1 h2

/-- The ranges that a walk may write when it writes in region 0 only. -/
def limF (s : Site) : List (Nat × Nat × Nat) := (0, 0, 8) :: s.dirt.map fun r => (0, r.1, r.2)

omit [Host] in
theorem limF_ok (s : Site) : limOk s (limF s) = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  rcases List.mem_cons.mp hp with rfl | hp
  · simp
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    simp only [beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
    exact .inr ⟨r, hr, Nat.le_refl _, Nat.le_refl _⟩

/-- **`Run` across a walk that writes in the frame only.** -/
theorem Run.leaf (hs : s.Ok) (h0 : StartOk s rt S σ0 m0) (hA : AtC s k m0 A g st) (hAc : s.IsCut A rsA)
    (h : Run s rt S σ0 m0 old new txt σ st.data) (hm : Match (A.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hl : limOk s lim = true) (hw : writesWithin Sy lim = true) :
    Run s rt S σ0 m0 old new txt σ st'.data :=
  h.write h0 (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) hm.df
    (fun _ hq => .inl (limOk_stk hs h0 (hA.stat hs hAc) hAc hl hq)) fun _ ht => .inl ⟨ht, fun _ hi hq =>
      h.txt_stk h0 ht hi (limOk_stk hs h0 (hA.stat hs hAc) hAc hl hq)⟩

/-- `σs` gives no common ghost. -/
def sigOk (σs : List (Nat × Sym)) : Bool := σs.all fun q => decide (30 ≤ q.1)

theorem Stat.sub (hs : s.Ok) (hst : Stat s m0 g) {σs : List (Nat × Sym)} (h : sigOk σs = true) {c : Cut2}
    {d : MachineData} : Stat s m0 (gOf σs (c.envAt k g d)) := by
  have key : ∀ j < 30, gOf σs (c.envAt k g d) j = g j := fun j hj => by
    have : σs.lookup j = none := by
      rw [List.lookup_eq_none_iff]
      intro q hq
      have := List.all_eq_true.mp h q hq
      simp only [decide_eq_true_eq] at this
      simp only [bne_iff_ne, ne_eq]
      omega
    unfold gOf sv
    rw [this]
    rfl
  refine ⟨(key 17 (by omega)).trans hst.base, fun x hx => (key _ ?_).trans (hst.labs x hx)⟩
  have hlt := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hx)).1
  have := hs.few
  omega

/-- **A state at a cut**, from what its registers and its words are: for the start of the code, and for a cut that names
its values in another way. -/
theorem mkAt (hs : s.Ok) (h0 : StartOk s rt S σ0 m0) (hsz : ∀ x ∈ s.labT, 0 < x.2) {d : MachineData}
    (h : Run s rt S σ0 m0 old new txt σ d) (hf : Fixed m0 s.fsz g) (hst : Stat s m0 g) {i ret sp : Nat}
    {regs : List (Reg64 × Sym)} {words : List Write} {rs : List (Nat × Nat)} {ro : List Nat}
    (hp : Pieces s S σ0 m0 σ g rs (s.cut i regs words ret rs ro sp).ro)
    (hsp : rspOf d = s.base m0 + BitVec.ofNat 64 sp)
    (hr : ∀ p ∈ regs, reg d p.1 = p.2.eval ((s.cut i regs words ret rs ro sp).envAt k g d))
    (hw : ∀ w ∈ words, ∀ j < w.n, d.dmem.get? (((s.cut i regs words ret rs ro sp).envAt k g d).base w.r +
      BitVec.ofNat 64 (w.off + j)) = some (byteOf (w.v.eval ((s.cut i regs words ret rs ro sp).envAt k g d)) j)) :
    AtC s k m0 (s.cut i regs words ret rs ro sp) g ⟨d, Host.addrOf (k + i)⟩ := by
  have hc : s.IsCut (s.cut i regs words ret rs ro sp) rs := s.cut_is ..
  have hreg : ∀ r, ((s.cut i regs words ret rs ro sp).envAt k g d).base r =
      (((s.cut i regs words ret rs ro sp).regions g)[r]?.map (·.1)).getD 0 := fun r => rfl
  have hl : ∀ x ∈ s.labT.zipIdx, ((s.cut i regs words ret rs ro sp).envAt k g d).base (x.2 + 1) = addrOf x.1.1 := by
    intro x hx
    have hi := List.mem_zipIdx_iff_getElem?.mp hx
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    rw [hreg, Cut.regions_get, hc.rs, List.getElem?_append_left (by simp [Site.rsS]; omega)]
    simp only [Site.rsS, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_zipIdx, hi, Option.map_some,
      Option.getD_some, Nat.zero_add]
    exact hst.labs x hx
  refine ⟨rfl, hf, hp.wf hs h0 h hst hc hsz, Cut2.match_of (fun p hp => ?_) (fun w hw' j hj => ?_) (fun p hp => ?_)
    (fun p hp => (by cases hp)) (fun p hp => (by cases hp)) (fun p hp => (by cases hp)),
    fun p hn => absurd trivial hn, fun q hq => absurd (.inr (.inl trivial)) hq,
    fun r b n hb hn => absurd (by rw [hc.born]; exact List.mem_range.mpr (regions_lt hb)) hn,
    fun _ _ _ _ _ _ _ => .inl trivial, trivial⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · show rspOf d = ((s.cut i regs words ret rs ro sp).envAt k g d).base 0 + BitVec.ofInt 64 (sp : Int)
      rw [hreg, Cut.regions_get, hc.rs, BitVec.ofInt_natCast, hsp]
      show _ = g 17 + _
      rw [hst.base]
    · exact hr p hp
  · rcases List.mem_append.mp hw' with hw' | hw'
    · exact hw w hw' j hj
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw'
      have hi := List.mem_zipIdx_iff_getElem?.mp hx
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      have hx' : ((gotLabel x.1, 8), x.2) ∈ s.labT.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by
        rw [Site.labT, List.getElem?_append_left (by simpa using hlt), List.getElem?_map, hi]
        rfl)
      have hg := (h.heap.rtAt.2.2.1 x.1 (hs.got _ (List.mem_of_getElem? hi))).1
      show d.dmem.get? (((s.cut i regs words ret rs ro sp).envAt k g d).base (x.2 + 1) + BitVec.ofNat 64 (0 + j)) = _
      rw [hl _ hx', Nat.zero_add]
      exact word_byte hg hj
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact hl x hx

/-- **A walk's leaf at a cut** `B`. -/
theorem edge (hs : s.Ok) (h0 : StartOk s rt S σ0 m0) (hsz : ∀ x ∈ s.labT, 0 < x.2) (hA : AtC s k m0 A g st)
    (hAc : s.IsCut A rsA) (hBc : s.IsCut B rsB) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : (sigOk σs && edgeOk2 σs A B s.n0 Sy lim) = true) (h : Run s rt S σ0 m0 old new txt σ st'.data)
    (hp : Pieces s S σ0 m0 σ (gOf σs (A.envAt k g st.data)) rsB B.ro) : AtC s k m0 B (gOf σs (A.envAt k g st.data)) st' := by
  rw [Bool.and_eq_true] at hok
  refine At2.next hA hm hpc hok.2 (hp.fresh hs h0 h ((hA.stat hs hAc).sub hs hok.1) hBc hsz)
    (fun q hq => by rw [hBc.aliases] at hq; cases hq) (fun q hq => by rw [hBc.bounds] at hq; cases hq)
    (fun _ _ => .inr trivial) trivial

/-- **The cut after a call.** The callee changes only `CallCh`: the runtime's memory, its stack, the blocks `bs`, and
the caller's bytes in the ranges `clim`. No region of the cut `A` past the common ones lies in `bs`. -/
theorem retC (hs : s.Ok) (h0 : StartOk s rt S σ0 m0) (hS : Sr ≤ S) (hA : AtC s k m0 A g st) (hAc : s.IsCut A rsA)
    (hBc : s.IsCut B rsB) {st1 st2 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (h : Run s rt S σ0 m0 old new txt σ st1.data) (hd : rspOf st1.data = s.base m0)
    {bs : List (BitVec 64 × Nat)} (hbs : ∀ b ∈ bs, b ∈ σ.live) {clim : List (Nat × Nat × Nat)}
    (hso : SameOutside st1.data.dmem st2.data.dmem (CallCh σ Sr bs (InLim (A.envAt k g st.data) clim) st1.data))
    (hsv : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r)
    (hrun : Run s rt S σ0 m0 old' new' txt' σ' st2.data) (hrs : ∀ r ∈ rsA, (∃ x ∈ σ.live, x ∉ bs ∧
      ∀ i < r.2, InRange x.1 x.2 (g r.1 + BitVec.ofNat 64 i)) ∨ Data s S σ0 m0 (g r.1) r.2)
    (hpc2 : st2.pc = Host.addrOf (k + B.i)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {lim : List (Nat × Nat × Nat)}
    (hcl : limOk s clim = true) (hok : callOk2 σs res resM A B B.rs.length Sy lim clim [] = true) :
    AtC s k m0 B (gC σs res resM (A.envAt k g st.data) st2.data) st2 := by
  have hst := hA.stat hs hAc
  have hstk : ∀ q, InLim (A.envAt k g st.data) clim q → s.Stk S m0 q := fun q hq => limOk_stk hs h0 hst hAc hcl hq
  -- a byte of a region of `A` is data memory after the call, and as before outside `clim`
  have key : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n,
      (st2.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ (¬InLim (A.envAt k g st.data) clim (b + BitVec.ofNat 64 i) →
        st2.data.dmem.get? (b + BitVec.ofNat 64 i) = st1.data.dmem.get? (b + BitVec.ofNat 64 i)) := by
    intro r b n hb i hi
    have far : ∀ q, Far σ0 m0 q → ¬scratch st1.data Sr q → (st2.data.dmem.get? q).isSome ∧
        (¬InLim (A.envAt k g st.data) clim q → st2.data.dmem.get? q = st1.data.dmem.get? q) := fun q hq hns => by
      refine ⟨(hrun.far hq).1, fun hc => hso _ ?_⟩
      have hf := h.far hq
      rintro (hx | hx | ⟨b', hb', hx⟩ | hx | hx)
      · exact hf.2.1 hx
      · exact hns hx
      · exact hf.2.2 b' (hbs b' hb') hx
      · exact hc hx
      · exact not_none_of_some hf.1 hx
    rcases Nat.lt_or_ge r s.n0 with hr | hr
    · have hfar : Far σ0 m0 (b + BitVec.ofNat 64 i) ∧ ¬scratch st1.data Sr (b + BitVec.ofNat 64 i) := by
        have h3 := h0.top
        have h4 := h0.lowB
        rcases hst.region hAc.rs hr hb with ⟨-, rfl, rfl⟩ | ⟨-, x, hx, rfl, rfl⟩
        · have hv : (s.base m0 + BitVec.ofNat 64 i).toNat = (s.base m0).toNat + i := toNat_add_ofNat _ _ (by omega)
          exact ⟨(h0.stk _ ⟨by omega, by omega⟩).1, fun hq => by
            have := (scratch_low hs h0 hS hd hq).2
            omega⟩
        · have hl := (h0.lab hs x hx).2 _ (inRange_lt hi)
          exact ⟨hl.1, fun hq => hl.2 (scratch_low hs h0 hS hd hq).1.1⟩
      exact far _ hfar.1 hfar.2
    · obtain ⟨v, hv, rfl⟩ := own_region hAc.rs hr hb
      rcases hrs _ (List.mem_of_getElem? hv) with ⟨x, hx, hxb, hin⟩ | hD
      swap
      · have := hD.2.2 _ (inRange_lt hi)
        exact far _ this.1 fun hq => this.2 (scratch_low hs h0 hS hd hq).1.1
      have he := hso _ (h.blk_off h0 (.of_base hs h0 hS hd) hstk hbs hx hxb (hin i hi))
      refine ⟨?_, fun _ => he⟩
      rw [he]
      obtain ⟨j, hj, e⟩ := exists_off (hin i hi)
      rw [e]
      exact (h.heap.rtAt.2.1.2.2 x hx).1 j hj
  refine At2.call_result (Qc := fun _ d => d = st2.data) (Rc := fun a => ¬(∃ (r : Nat) (b : BitVec 64) (n : Nat),
      (A.regions g)[r]? = some (b, n) ∧ ∃ i < n, a = b + BitVec.ofNat 64 i)) hA hm rfl hok hpc2 hsp2 rfl
    fun st2' he => ?_
  rw [he]
  refine ⟨⟨fun a ha => ?_, fun _ _ => .inl trivial, fun r b n hb i hi hn => hn ⟨r, b, n, hb, i, hi, rfl⟩,
    fun a ha hma => ?_, hsv⟩, (fun c hc => absurd hc List.not_mem_nil), fresh2_none (Nat.le_refl _),
    (fun q hq => by rw [hBc.aliases] at hq; cases hq), (fun q hq => by rw [hBc.bounds] at hq; cases hq),
    fun _ _ => .inr (.inr (.inl trivial)), trivial⟩
  · obtain ⟨r, b, n, hb, i, hi, rfl⟩ := Classical.byContradiction fun hn => ha (.inr (.inl hn))
    exact (key r b n hb i hi).2 fun hc => ha (.inl hc)
  · obtain ⟨r, b, n, hb, i, hi, rfl⟩ := Classical.byContradiction fun hn => ha ⟨hn, .inl trivial⟩
    exact (key r b n hb i hi).1

/-- The regions `rs` of a cut are off the blocks `bs` that a callee takes. -/
def Keeps (s : Site) (S : Nat) (σ0 : RtState) (m0 : MachineData) (σ : RtState) (bs : List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (rs : List (Nat × Nat)) : Prop :=
  ∀ r ∈ rs, (∃ x ∈ σ.live, x ∉ bs ∧ ∀ i < r.2, InRange x.1 x.2 (g r.1 + BitVec.ofNat 64 i)) ∨ Data s S σ0 m0 (g r.1) r.2

/-- RSP at a leaf. -/
theorem AtC.rsp (hs : s.Ok) (hA : AtC s k m0 A g st) (hAc : s.IsCut A rsA)
    (hm : Match (A.envAt k g st.data) Sy st'.data) {o : Nat} (h : Sy.reg .rsp = some (.ptr 0 (o : Int))) :
    rspOf st'.data = s.base m0 + BitVec.ofNat 64 o := by
  refine (hm.regs _ _ h).trans ?_
  show (((A.regions g)[0]?).map (·.1)).getD 0 + BitVec.ofInt 64 (o : Int) = _
  rw [Cut.regions_get, hAc.rs, BitVec.ofInt_natCast]
  show g 17 + _ = _
  rw [(hA.stat hs hAc).base]

theorem AtC.rsp0 (hs : s.Ok) (hA : AtC s k m0 A g st) (hAc : s.IsCut A rsA)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (h : Sy.reg .rsp = some (.ptr 0 0)) :
    rspOf st'.data = s.base m0 := (hA.rsp hs hAc hm (o := 0) h).trans (BitVec.add_zero _)

/-- **A call that takes the blocks `bs` back**, from a walk that writes in the frame only. -/
theorem AtC.release (hs : s.Ok) (h0 : StartOk s rt S σ0 m0) (hS : Sr ≤ S) (hA : AtC s k m0 A g st)
    (hAc : s.IsCut A rsA) (hBc : s.IsCut B rsB) (h : Run s rt S σ0 m0 old new txt σ st.data)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hsp : Sy.reg .rsp = some (.ptr 0 0))
    (hw : writesWithin Sy (limF s) = true) {l : Label}
    (hpc : Stop.Ok (A.envAt k g st.data) k st' (.call l B.i)) {bs : List (BitVec 64 × Nat)}
    {Pc : MachineData → Prop} (hspec : Spec (Kraken.Labels.label! l) Pc fun m m' =>
      ∃ σ', RtPostRel rt Sr σ σ' (InRegions bs) (InRegions bs) m m' ∧ σ.live.Perm (bs ++ σ'.live) ∧ m'.df = false ∧
        HoleKept m m')
    (hPc : Run s rt S σ0 m0 old new txt σ st'.data → CallAt s S Sr m0 st'.data → Pc st'.data)
    (hnew : ∀ b, b ∈ new ↔ b ∈ bs ∨ b ∈ new') (hdj : ∀ b ∈ bs, b ∉ new')
    (ht : ∀ t ∈ txt', t ∈ txt ∧ ∃ x ∈ new', TxtIn t x) (hrs : Keeps s S σ0 m0 σ bs g rsA) {σs : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} (hok : callOk2 σs res [] A B B.rs.length Sy (limF s) [] [] = true)
    {R : MachineState → Prop} (cont : ∀ st2 σ', AtC s k m0 B (gC σs res [] (A.envAt k g st.data) st2.data) st2 →
      Run s rt S σ0 m0 old new' txt' σ' st2.data → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st' := by
  have h1 := h.leaf hs h0 hA hAc hm (limF_ok s) hw
  have hd := hA.rsp0 hs hAc hm hsp
  have hc := CallAt.of_base hs h0 hS hd
  refine call_leaf hpc hspec (hPc h1 hc) fun st2 hpc2 hsp2 ⟨σ', p1, p2, p3, p4⟩ => ?_
  obtain ⟨q1, q2⟩ := h1.release h0 hc p1 p2 p4 p3 hnew hdj ht
  refine cont st2 σ' (retC hs h0 hS hA hAc hBc hm h1 hd (fun b hb => h.heap.mem_live ((hnew b).mpr (.inl hb)))
    (clim := []) (q1.mono fun q hq => ?_) p1.1.1 q2 hrs hpc2 hsp2 rfl hok) q2
  exact hq.imp_right (Or.imp_right (Or.imp_right (Or.imp_left False.elim)))

/-- `free`'s contract for a live block, in the form of a call that takes blocks back. -/
theorem free_spec (hf : FreeSpec rt Sr) (b : BitVec 64 × Nat) (hb : b ∈ σ.live) (h0 : b.1 ≠ 0) :
    Spec (Kraken.Labels.label! "free") (fun m => FreePre rt Sr σ b.2 m ∧ m.df = false ∧ reg m .rdi = b.1) fun m m' =>
      ∃ σ', RtPostRel rt Sr σ σ' (InRegions [b]) (InRegions [b]) m m' ∧ σ.live.Perm ([b] ++ σ'.live) ∧
        m'.df = false ∧ HoleKept m m' := fun m hm => by
  refine Eventually.mono (hf σ b.2 m ⟨hm.1, hm.2.1⟩) fun st ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, ?_⟩
  obtain ⟨σ', p1, p2, p3⟩ := free_post hm.2.2 h0 h3
  have he : InRegions [b] = InRange b.1 b.2 := funext fun q => propext
    ⟨fun ⟨_, hx, hq⟩ => List.mem_singleton.mp hx ▸ hq, fun hq => ⟨b, List.mem_singleton_self _, hq⟩⟩
  exact ⟨σ', by rw [he]; exact p1, by rw [p2]; exact List.perm_cons_erase hb, h4, p3⟩

/-- **`free` of a block that the run holds**, from a walk that writes in the frame only. -/
theorem AtC.free (hs : s.Ok) (h0 : StartOk s rt S σ0 m0) (hS : Sr ≤ S) (hf : FreeSpec rt Sr)
    (hA : AtC s k m0 A g st) (hAc : s.IsCut A rsA) (hBc : s.IsCut B rsB)
    (h : Run s rt S σ0 m0 old new txt σ st.data) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hsp : Sy.reg .rsp = some (.ptr 0 0)) (hw : writesWithin Sy (limF s) = true)
    (hpc : Stop.Ok (A.envAt k g st.data) k st' (.call "free" B.i)) {b : BitVec 64 × Nat} (hrdi : reg st'.data .rdi = b.1)
    (hnew : ∀ x, x ∈ new ↔ x = b ∨ x ∈ new') (hdj : b ∉ new') (ht : ∀ t ∈ txt', t ∈ txt ∧ ∃ x ∈ new', TxtIn t x)
    (hrs : Keeps s S σ0 m0 σ [b] g rsA) {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    (hok : callOk2 σs res [] A B B.rs.length Sy (limF s) [] [] = true)
    {R : MachineState → Prop} (cont : ∀ st2 σ', AtC s k m0 B (gC σs res [] (A.envAt k g st.data) st2.data) st2 →
      Run s rt S σ0 m0 old new' txt' σ' st2.data → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st' :=
  have hl := h.heap.mem_live ((hnew b).mpr (.inl rfl))
  hA.release hs h0 hS hAc hBc h hm hsp hw hpc (free_spec hf b hl (h.heap.rtAt.2.1.2.2 b hl).2.2.1)
    (fun h1 hc => ⟨h1.freePre h0 hc hrdi hl, h1.df, hrdi⟩)
    (fun x => by rw [List.mem_singleton]; exact hnew x) (fun x hx => List.mem_singleton.mp hx ▸ hdj) ht hrs hok cont

/-! ## Another description of the same state -/

/-- The cut `A` says nothing of the ghosts `J`. -/
def freeOk (A : Cut2) (J : List Nat) : Bool :=
  J.all fun j => decide (18 ≤ j) && stFree (some j) A.S && A.rs.all fun r => r.1 != j

/-- **The ghosts that a cut does not name** may have any value. -/
theorem AtC.ghosts (hAc : s.IsCut A rsA) : ∀ {J : List Nat} {g g' : Nat → BitVec 64}, freeOk A J = true →
    AtC s k m0 A g st → (∀ j, j ∉ J → g' j = g j) → AtC s k m0 A g' st
  | [], g, g', _, hA, h => by
    have : g' = g := funext fun j => h j List.not_mem_nil
    rwa [this]
  | j :: J, g, g', hf, hA, h => by
    simp only [freeOk, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨h18, hS⟩, hr⟩, hf'⟩ := hf
    let g1 : Nat → BitVec 64 := fun i => if i = j then g j else g' i
    have h1 : AtC s k m0 A g1 st := AtC.ghosts hAc (J := J) hf' hA fun i hi => by
      show (if i = j then g j else g' i) = g i
      split
      · rename_i he
        rw [he]
      · rename_i he
        exact h i fun hc => (List.mem_cons.mp hc).elim he hi
    have hag : ∀ i, i ≠ j → g' i = g1 i := fun i hi => by
      show _ = if i = j then g j else g' i
      rw [ite_eq_right hi]
    have hreg : A.regions g' = A.regions g1 := List.map_congr_left fun r hr' => by
      have := List.all_eq_true.mp hr r hr'
      simp only [bne_iff_ne, ne_eq] at this
      rw [hag _ this]
    have henv : A.envAt k g' st.data = { A.envAt k g1 st.data with vars := g', ret := (A.envAt k g1 st.data).ret } := by
      show Cut.env _ _ _ _ = _
      unfold Cut.env
      rw [hreg]
      rfl
    refine ⟨h1.pc, h1.fixed.of_low fun i hi => hag i (by omega), ?_, ?_, h1.kept, fun q hq =>
      absurd (.inr (.inl trivial)) hq, fun r b n hb hn => ?_, fun _ _ _ _ _ _ _ => .inl trivial, trivial⟩
    · rw [henv]
      exact ⟨h1.wf.noWrap, h1.wf.mapped, h1.wf.disjointOf⟩
    · rw [henv]
      exact Match.vars h1.m hS ⟨fun i hi => hag i fun he => hi (by rw [he]), fun _ => rfl⟩
    · exact absurd (by rw [hAc.born]; exact List.mem_range.mpr (regions_lt hb)) hn

/-- Each register of the cut has the value that the cut gives it: none is named twice. -/
def regsOnce (A : Cut2) : Bool := A.regs.all fun p => A.S.reg p.1 == some p.2

/-- **More of a state at a cut**: `B` has the same directive and regions as `A`, and each of its registers and words is
one of `A`'s or is given. -/
theorem AtC.more (hA : AtC s k m0 A g st) (hAc : s.IsCut A rsA) (hBc : s.IsCut B rsA) (hi : B.i = A.i)
    (hro : B.ro = A.ro) (hret : B.ret = A.ret) (hv : B.vregs = []) (h1 : regsOnce A = true)
    (hr : ∀ p ∈ B.regs, p ∈ A.regs ∨ reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hw : ∀ w ∈ B.words, w ∈ A.words ∨ ∀ i < w.n, st.data.dmem.get? ((A.envAt k g st.data).base w.r +
      BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval (A.envAt k g st.data)) i)) (hs : s.Ok) :
    AtC s k m0 B g st := by
  have hreg : B.regions g = A.regions g := by
    unfold Cut.regions
    rw [hBc.rs, hAc.rs]
  have henv : B.envAt k g st.data = A.envAt k g st.data := by
    show Cut.env _ _ _ _ = Cut.env _ _ _ _
    unfold Cut.env
    rw [hreg, hro, hret]
  have hst := hA.stat hs hAc
  refine ⟨by rw [hi]; exact hA.pc, hA.fixed, by rw [henv]; exact hA.wf, Cut2.match_of (fun p hp => ?_)
    (fun w hw' i hi' => ?_) (fun p hp => ?_) (fun p hp => (by rw [hBc.aliases] at hp; cases hp))
    (fun p hp => (by rw [hv] at hp; cases hp)) (fun p hp => (by rw [hBc.bounds] at hp; cases hp)), hA.kept,
    fun q hq => absurd (.inr (.inl trivial)) hq, fun r b n hb hn => absurd (by
      rw [hBc.born]; exact List.mem_range.mpr (regions_lt hb)) hn, fun _ _ _ _ _ _ _ => .inl trivial, trivial⟩
  · show _ = p.2.eval (B.envAt k g st.data)
    rw [henv]
    rcases hr p hp with hp | hp
    · exact hA.m.regs _ _ (beq_iff_eq.mp (List.all_eq_true.mp h1 p hp))
    · exact hp
  · show st.data.dmem.get? ((B.envAt k g st.data).base w.r + _) = some (byteOf (w.v.eval (B.envAt k g st.data)) i)
    rw [henv]
    rcases hw w hw' with hw | hw
    · exact hA.m.known w hw i hi'
    · exact hw i hi'
  · show (B.envAt k g st.data).base p.2 = _
    rw [henv]
    rw [hBc.labels] at hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact hA.m.labels x.1.1 (x.2 + 1) (by show A.labels.lookup _ = _; rw [hAc.labels]; exact hs.labs x hx)

end

end

end ProverAsm.Runtime.HeapRun
