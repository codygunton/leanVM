module

public import ProverAsm.Runtime.X64.HeapTrack
public import ProverAsm.Runtime.X64.CallRule
public import ProverAsm.Runtime.Fragment
public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds
public import Elf.X64.Sym.Cfg.Call2

/-!
# The walk of a function that allocates: what its cuts and steps share

A function is entered at `m0` with a frame of `F` bytes, the slot of its callees' return address among them. It reads bytes of its caller (`Rd`), writes others (`Wr`), and holds heap blocks that it
has allocated (`new`).

- `Fx`, `Ok`: a call, and what it finds at its entry. `Hp`: the heap at a state.
- `Lay`: what all cuts have. `Lay.cut`: a cut with the frame, the caller's read-only regions, read-only parts of blocks, and written regions. `Regs`: what a cut's regions are.
- `HAt`: the machine at a cut, with the blocks `new` and the cut's facts. `HAt.start` a first cut, `HAt.edge` a walk's leaf at the next cut, `HAt.leave` the return.
- `Same`: the bytes that a step leaves as they were. Each step gives it to the next cut's facts.
-/

namespace ProverX64V3Clmul.Whir.Open.HeapWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.ChunkWalk (toNat_sub toNat_off apart_of)
open ProverAsm.Statement.Commit.X64 (InRegions)

@[expose] public section

/-- A call entered at `m0`: the runtime, its state, the stack and the frame, the caller's bytes that the function reads, and those that it writes, and the caller's
blocks that the call is given: it holds them at the entry, as blocks of its own. -/
structure Fx where
  rt : Runtime
  σ0 : RtState
  m0 : MachineData
  S : Nat
  F : Nat
  Rd : BitVec 64 → Prop
  Wr : BitVec 64 → Prop
  gv : List (BitVec 64 × Nat) := []

namespace Fx
variable (x : Fx)

/-- The frame and the return address. -/
def Fr (q : BitVec 64) : Prop := (rspOf x.m0).toNat ≤ q.toNat + x.F ∧ q.toNat < (rspOf x.m0).toNat + 8

/-- The bytes that the function writes besides its blocks. -/
def St (q : BitVec 64) : Prop := scratchRet x.m0 x.S q ∨ x.Wr q

/-- The outer memory of the cuts. -/
def Out (q : BitVec 64) : Prop := ¬ (x.Fr q ∨ x.Rd q)

end Fx

/-- **What the call finds.** -/
structure Ok [Kraken.Labels] (x : Fx) : Prop where
  stk : StackOk x.m0 x.S
  room : x.F ≤ x.S
  al : (rspOf x.m0).toNat % 16 = 8
  fal : x.F % 16 = 0
  st : StOk x.σ0 x.m0 x.gv x.St
  wr : ∀ q, x.Wr q → ¬ scratchRet x.m0 x.S q
  rd : ∀ q, x.Rd q → ¬ HeapBase x.σ0 x.m0 x.gv q ∧ ¬ x.St q

/-- **The heap at a state**: the function holds the blocks `new`. -/
def Hp [Kraken.Labels] (x : Fx) (new : List (BitVec 64 × Nat)) (d : MachineData) : Prop :=
  (∃ σ, Heap x.rt x.σ0 x.m0 x.St x.gv new [] σ d) ∧ d.df = false

/-- `n` bytes from `b` of the bytes `X`. -/
def In (X : BitVec 64 → Prop) (b : BitVec 64) (n : Nat) : Prop := NoWrap b n ∧ 0 < n ∧ ∀ i < n, X (b + BitVec.ofNat 64 i)

/-- `n` bytes from `b` are part of the block `c`. -/
def Part (c : BitVec 64 × Nat) (b : BitVec 64) (n : Nat) : Prop := ∃ o, b = c.1 + BitVec.ofNat 64 o ∧ o + n ≤ c.2 ∧ 0 < n

/-- `n` bytes from `b` are part of a block of `new`. -/
def Bl (new : List (BitVec 64 × Nat)) (b : BitVec 64) (n : Nat) : Prop := ∃ c ∈ new, Part c b n

/-- The bytes that the function may read at a state. -/
def Live (x : Fx) (new : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop := x.Rd q ∨ x.Wr q ∨ ∃ c ∈ new, InRange c.1 c.2 q

/-- **The bytes that a step which writes `W` leaves as they were.** -/
def Same (x : Fx) (new : List (BitVec 64 × Nat)) (d d' : DataMem) (W : BitVec 64 → Prop) : Prop := ∀ q, Live x new q → ¬ W q → d'.get? q = d.get? q

/-- **What a cut's regions are**: the frame; read-only bytes of the caller; bytes of the caller that the function writes, or parts of blocks. A region that is written is apart from the others. A bound is the alignment of a slot of the frame, or of a region. -/
structure Regs (x : Fx) (A : Cut2) (new : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) : Prop where
  fr : A.rs[0]? = some (17, x.F + 8)
  lo : 0 ∉ A.born ∧ 0 ∉ A.ro
  dirty : A.dirty = [(0, 0, x.F)]
  bound : ∀ q ∈ A.bounds, (∃ o, q = alignFactAt 0 o 16 ∧ (o + 8) % 16 = 0) ∨
    ∃ r e b n, q = alignFactAt r 0 (2 ^ e) ∧ e < 64 ∧ (A.regions g)[r]? = some (b, n) ∧ b.toNat % 2 ^ e = 0
  get : ∀ r b n, r ≠ 0 → (A.regions g)[r]? = some (b, n) → (r ∉ A.born ∧ r ∈ A.ro ∧ In x.Rd b n) ∨ (r ∈ A.born ∧ (In x.Wr b n ∨ Bl new b n))
  sep : ∀ r r' b n b' n', r ≠ 0 → r' ≠ 0 → r ≠ r' → (A.regions g)[r]? = some (b, n) → (A.regions g)[r']? = some (b', n') → (r ∉ A.ro ∨ r' ∉ A.ro) → Apart b n b' n'

def noH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- **At cut `A`**, with the blocks `new` and the facts `P`. -/
structure HAt [Host] (x : Fx) (k : Nat) (A : Cut2) (new : List (BitVec 64 × Nat)) (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop where
  at2 : At2 k x.m0 x.F x.Out noH A (fun _ _ ↦ True) g st (some x.Out)
  hp : Hp x new st.data
  regs : Regs x A new g
  p : P g st.data

/-- **What all cuts have**: the frame's size, the caller's read-only regions (a ghost for the base, and the size), the labels, the known words, the aligned slots of the frame. -/
structure Lay where
  F : Nat
  ro : List (Nat × Nat)
  labs : List (Label × Nat) := []
  words : List Write
  al : List Nat := []

/-- A cut at directive `i`: the caller's read-only regions `rd` besides `L.ro`, the read-only parts `rb` of blocks, and the written regions `ow`. -/
def Lay.cut (L : Lay) (i : Nat) (rd rb ow : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write) (vregs : List (RegMm × List Sym) := [])
    (aliases : List (Sym × Nat × Int) := []) (ret : Nat := 0) : Cut2 where
  i := i
  rs := (17, L.F + 8) :: (L.ro ++ rd ++ rb ++ ow)
  regs := regs
  vregs := vregs
  words := words ++ L.words
  bounds := L.al.map fun o ↦ alignFactAt 0 o 16
  aliases := aliases
  ro := List.range' 1 (L.ro ++ rd ++ rb).length
  dirty := [(0, 0, L.F)]
  born := List.range' ((L.ro ++ rd).length + 1) (rb ++ ow).length
  labels := L.labs
  ret := ret

/-- The shape of `Lay.cut`. -/
structure Shape (L : Lay) (rd rb ow : List (Nat × Nat)) (B : Cut2) : Prop where
  rs : B.rs = (17, L.F + 8) :: (L.ro ++ rd ++ rb ++ ow)
  ro : B.ro = List.range' 1 (L.ro ++ rd ++ rb).length
  dirty : B.dirty = [(0, 0, L.F)]
  born : B.born = List.range' ((L.ro ++ rd).length + 1) (rb ++ ow).length
  bounds : B.bounds = L.al.map fun o ↦ alignFactAt 0 o 16

/-- **The check of an edge** that writes the frame and the ranges `lim` of written regions. -/
def edgeC (F : Nat) (σ : List (Nat × Sym)) (A B : Cut2) (S : SState) (lim : List (Nat × Nat × Nat) := []) : Bool :=
  edgeOkF 18 σ A B 1 S ((0, 0, F) :: lim) && covered σ [] A B (0, 0, F) && lim.all fun q ↦ A.born.contains q.1 && Nat.ble q.2.2 (sizeAt A.toCut q.1)

end

public section

theorem Lay.cut_shape (L : Lay) (i : Nat) (rd rb ow : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write) (vregs : List (RegMm × List Sym))
    (al : List (Sym × Nat × Int)) (ret : Nat) : Shape L rd rb ow (L.cut i rd rb ow regs words vregs al ret) := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem shift_add (b : BitVec 64) (o i : Nat) : b + BitVec.ofNat 64 o + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem Part.in_ {c : BitVec 64 × Nat} {b : BitVec 64} {n : Nat} (h : Part c b n) {i : Nat} (hi : i < n) : InRange c.1 c.2 (b + BitVec.ofNat 64 i) := by
  obtain ⟨o, rfl, ho, -⟩ := h
  rw [shift_add]
  exact inRange_lt (by omega)

theorem Part.noWrap {c : BitVec 64 × Nat} {b : BitVec 64} {n : Nat} (h : Part c b n) (hc : NoWrap c.1 c.2) : NoWrap b n := by
  obtain ⟨o, rfl, ho, h0⟩ := h
  unfold NoWrap at hc ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem Part.whole {c : BitVec 64 × Nat} (h : 0 < c.2) : Part c c.1 c.2 := ⟨0, (BitVec.add_zero _).symm, by omega, h⟩

/-- Two parts of one block at different places are apart. -/
theorem Part.apart {c : BitVec 64 × Nat} (hc : NoWrap c.1 c.2) {o o' n n' : Nat} (h : o + n ≤ c.2) (h' : o' + n' ≤ c.2) (hd : o + n ≤ o' ∨ o' + n' ≤ o) (h0 : 0 < n)
    (h0' : 0 < n') : Apart (c.1 + BitVec.ofNat 64 o) n (c.1 + BitVec.ofNat 64 o') n' := by
  unfold NoWrap at hc
  unfold Apart
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

section
variable [Kraken.Labels] {x : Fx} {new : List (BitVec 64 × Nat)} {d : MachineData}

theorem Ok.rsp (h : Ok x) : x.S ≤ (rspOf x.m0).toNat ∧ (rspOf x.m0).toNat + 8 ≤ 2 ^ 64 := ⟨h.stk.1, h.stk.2.1⟩

theorem Ok.scr (h : Ok x) (q : BitVec 64) : scratch x.m0 x.S q ↔ (rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (rspOf x.m0).toNat := by
  have h1 := h.rsp
  unfold scratch
  rw [inRange_iff (by rw [toNat_sub h1.1]; omega), toNat_sub h1.1]
  omega

theorem Ok.scrR (h : Ok x) (q : BitVec 64) : scratchRet x.m0 x.S q ↔ (rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (rspOf x.m0).toNat + 8 := by
  have h1 := h.rsp
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub h1.1]; omega), toNat_sub h1.1]
  omega

theorem Ok.fr (h : Ok x) {q : BitVec 64} (hq : x.Fr q) : scratchRet x.m0 x.S q := by
  have := h.room; have := h.rsp
  unfold Fx.Fr at hq
  exact (h.scrR q).2 (by omega)

/-- The frame's base. -/
theorem Ok.fb (h : Ok x) {g : Nat → BitVec 64} (hf : Fixed x.m0 x.F g) : (g 17).toNat + x.F = (rspOf x.m0).toNat := by
  have hb := congrArg BitVec.toNat hf.base
  have hr := h.room
  have h1 := h.rsp
  have := (rspOf x.m0).isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.F < 2 ^ 64)] at hb
  have := (g 17).isLt
  omega

omit [Kraken.Labels] in
/-- The frame's base, as an address. -/
theorem base_eq {g : Nat → BitVec 64} (hf : Fixed x.m0 x.F g) : g 17 = rspOf x.m0 - BitVec.ofNat 64 x.F := by
  rw [← hf.base, BitVec.add_sub_cancel]

/-- A frame byte. -/
theorem Ok.frameB (h : Ok x) {g : Nat → BitVec 64} (hf : Fixed x.m0 x.F g) {i : Nat} (hi : i < x.F + 8) :
    x.Fr (g 17 + BitVec.ofNat 64 i) ∧ (g 17 + BitVec.ofNat 64 i).toNat = (g 17).toNat + i := by
  have hb := h.fb hf
  have h1 := h.rsp
  have e := toNat_off (a := g 17) (n := x.F + 8) (by unfold NoWrap; omega) hi
  exact ⟨by unfold Fx.Fr; rw [e]; omega, e⟩

/-- **The heap at the entry**: the function holds the blocks that it is given. -/
theorem Hp.start (h : RtAt x.rt x.σ0 x.m0.dmem) (hg : ∀ b ∈ x.gv, b ∈ x.σ0.live) (hdf : x.m0.df = false) : Hp x x.gv x.m0 := by
  refine ⟨⟨x.σ0, ?_⟩, hdf⟩
  exact {
    rtAt := h
    thr := ⟨rfl, rfl⟩
    kept := fun _ _ hs ↦ hs
    same := fun _ _ ↦ rfl
    own := fun _ hq ↦ .inl hq
    live := fun b ↦ ⟨fun hb ↦ or_iff_not_imp_right.mpr fun hn ↦ ⟨hb, hn⟩, fun hb ↦ hb.elim (·.1) (hg b)⟩
    base := fun b hb _ hq ↦ .inr (.inr ⟨b, hb, hq⟩)
    fresh := fun _ hb hc ↦ hc.2 hb
    txt := fun _ ht ↦ absurd ht List.not_mem_nil }

theorem Hp.byte (h : Hp x new d) {c : BitVec 64 × Nat} (hc : c ∈ new) {q : BitVec 64} (hq : InRange c.1 c.2 q) : (d.dmem.get? q).isSome ∧ HeapBase x.σ0 x.m0 x.gv q :=
  ⟨(h.1.choose_spec.blk hc hq).1, h.1.choose_spec.base c hc q hq⟩

theorem Hp.noWrap (h : Hp x new d) {c : BitVec 64 × Nat} (hc : c ∈ new) : NoWrap c.1 c.2 := by
  obtain ⟨⟨σ, h⟩, -⟩ := h
  exact (h.rtAt.2.1.2.2 c (h.mem_live hc)).2.1

/-- A live block: its size, and its address. -/
theorem Hp.size (h : Hp x new d) {c : BitVec 64 × Nat} (hc : c ∈ new) : 0 < c.2 ∧ c.2 < 2 ^ 63 ∧ c.1 ≠ 0 ∧ c.1.toNat + c.2 < 2 ^ 64 := by
  obtain ⟨⟨σ, h⟩, -⟩ := h
  have := h.rtAt.2.1.2.2 c (h.mem_live hc)
  exact ⟨this.2.2.2.2.1, Nat.lt_trans this.2.2.2.1 (by decide), this.2.2.1, this.2.2.2.2.2⟩

/-- Parts of two blocks are apart. -/
theorem Hp.apart (h : Hp x new d) {c c' : BitVec 64 × Nat} (hc : c ∈ new) (hc' : c' ∈ new) (hne : c ≠ c') {b b' : BitVec 64} {n n' : Nat} (hp : Part c b n)
    (hp' : Part c' b' n') : Apart b n b' n' := by
  obtain ⟨⟨σ, hh⟩, -⟩ := id h
  refine apart_of hp.choose_spec.2.2 hp'.choose_spec.2.2 fun i hi j hj e ↦ ?_
  exact live_not_both hh.rtAt.2.1 (hh.mem_live hc) (hh.mem_live hc') hne (hp.in_ hi) (e ▸ hp'.in_ hj)

/-- A byte that the runtime may change is none that the function reads or writes of its caller's. -/
theorem Ok.base_off (h : Ok x) {q : BitVec 64} (hq : HeapBase x.σ0 x.m0 x.gv q) : ¬ x.St q ∧ ¬ x.Rd q := ⟨fun hs ↦ (h.st q hs).1 hq, fun hr ↦ (h.rd q hr).1 hq⟩

/-- What is no byte that the runtime may change is data memory at the entry, and stays so. -/
theorem Hp.mapped (h : Hp x new d) {q : BitVec 64} (hq : ¬ HeapBase x.σ0 x.m0 x.gv q) : (x.m0.dmem.get? q).isSome ∧ (d.dmem.get? q).isSome := by
  obtain ⟨⟨σ, hh⟩, -⟩ := h
  refine ⟨?_, ?_⟩
  · cases he : x.m0.dmem.get? q with
    | none => exact absurd (.inr (.inl (by rw [he]; rfl))) hq
    | some _ => rfl
  · cases he : d.dmem.get? q with
    | none => exact absurd (hh.none (by rw [he]; rfl)) hq
    | some _ => rfl

/-- What the function only reads is as at the entry. -/
theorem Hp.read (h : Hp x new d) (hx : Ok x) {q : BitVec 64} (hq : x.Rd q) : d.dmem.get? q = x.m0.dmem.get? q :=
  h.1.choose_spec.mem (hx.rd q hq).1 (hx.rd q hq).2

theorem Hp.live (h : Hp x new d) (hx : Ok x) {q : BitVec 64} (hq : Live x new q) : (d.dmem.get? q).isSome := by
  rcases hq with hq | hq | ⟨c, hc, hq⟩
  · exact (h.mapped (hx.rd q hq).1).2
  · exact (h.mapped (hx.st q (.inr hq)).1).2
  · exact (h.byte hc hq).1

/-! ## The regions -/

variable {L : Lay} {rd rb ow : List (Nat × Nat)} {A B : Cut2} {g : Nat → BitVec 64}

omit [Kraken.Labels] in
theorem Shape.get (hs : Shape L rd rb ow B) {r : Nat} {b : BitVec 64} {n : Nat} (hr : r ≠ 0) (hb : (B.regions g)[r]? = some (b, n)) :
    (r ∈ B.ro ∧ r ∉ B.born ∧ ∃ p ∈ L.ro ++ rd, b = g p.1 ∧ n = p.2) ∨ (r ∈ B.ro ∧ r ∈ B.born ∧ ∃ p ∈ rb, b = g p.1 ∧ n = p.2) ∨
      (∃ i p, r = (L.ro ++ rd ++ rb).length + 1 + i ∧ r ∉ B.ro ∧ r ∈ B.born ∧ ow[i]? = some p ∧ b = g p.1 ∧ n = p.2) := by
  rw [Cut.regions_get, hs.rs] at hb
  obtain ⟨⟨j, n'⟩, hq, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [hs.ro, hs.born]
  obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [List.getElem?_cons_succ] at hq
  generalize hl : L.ro ++ rd = l at hq ⊢
  by_cases h1 : r < (l ++ rb).length
  · rw [List.getElem?_append_left h1] at hq
    simp only [List.length_append] at h1 ⊢
    by_cases h2 : r < l.length
    · rw [List.getElem?_append_left h2] at hq
      exact .inl ⟨by simp; omega, by simp; omega, (j, n'), List.mem_of_getElem? hq, rfl, rfl⟩
    · rw [List.getElem?_append_right (by omega)] at hq
      exact .inr (.inl ⟨by simp; omega, by simp; omega, (j, n'), List.mem_of_getElem? hq, rfl, rfl⟩)
  · rw [List.getElem?_append_right (by omega)] at hq
    have := (List.getElem?_eq_some_iff.mp hq).1
    simp only [List.length_append] at h1 this ⊢
    exact .inr (.inr ⟨r - (l.length + rb.length), (j, n'), by omega, by simp; omega, by simp; omega, by simpa using hq, rfl, rfl⟩)

/-- **The regions of a cut of this shape.** -/
theorem Shape.regs (hs : Shape L rd rb ow B) (hF : L.F = x.F) (hal : ∀ o ∈ L.al, (o + 8) % 16 = 0) (hx : Ok x) (hp : Hp x new d)
    (h1 : ∀ p ∈ L.ro ++ rd, In x.Rd (g p.1) p.2) (h2 : ∀ p ∈ rb, Bl new (g p.1) p.2) (h3 : ∀ p ∈ ow, In x.Wr (g p.1) p.2 ∨ Bl new (g p.1) p.2)
    (h4 : ow.Pairwise fun p p' ↦ Apart (g p.1) p.2 (g p'.1) p'.2) (h5 : ∀ p ∈ ow, ∀ p' ∈ rb, Apart (g p.1) p.2 (g p'.1) p'.2) : Regs x B new g := by
  have sym : ∀ {a b : BitVec 64} {n n' : Nat}, Apart a n b n' → Apart b n' a n := fun h ↦ by unfold Apart at h ⊢; omega
  have rw : ∀ p ∈ L.ro ++ rd, ∀ p' ∈ ow, Apart (g p.1) p.2 (g p'.1) p'.2 := fun p hp1 p' hp' ↦ by
    obtain ⟨-, n1, R⟩ := h1 p hp1
    rcases h3 p' hp' with ⟨-, n2, W⟩ | ⟨c, hc, hP⟩
    · exact apart_of n1 n2 fun i hi j hj e ↦ (hx.rd _ (R i hi)).2 (.inr (e ▸ W j hj))
    · exact apart_of n1 hP.choose_spec.2.2 fun i hi j hj e ↦ (hx.rd _ (R i hi)).1 (e ▸ (hp.byte hc (hP.in_ hj)).2)
  refine ⟨by rw [hs.rs, hF]; rfl, ⟨by rw [hs.born]; simp, by rw [hs.ro]; simp⟩, by rw [hs.dirty, hF], fun q hq ↦ ?_, fun r b n hr hb ↦ ?_, fun r r' b n b' n' hr hr' hne hb hb' hro ↦ ?_⟩
  · rw [hs.bounds] at hq
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq
    exact .inl ⟨o, rfl, hal o ho⟩
  · rcases hs.get hr hb with ⟨e1, e2, p, hp', rfl, rfl⟩ | ⟨e1, e2, p, hp', rfl, rfl⟩ | ⟨i, p, -, e1, e2, hp', rfl, rfl⟩
    · exact .inl ⟨e2, e1, h1 p hp'⟩
    · exact .inr ⟨e2, .inr (h2 p hp')⟩
    · exact .inr ⟨e2, h3 p (List.mem_of_getElem? hp')⟩
  · rcases hs.get hr hb with ⟨e1, e2, p, hp1, rfl, rfl⟩ | ⟨e1, e2, p, hp1, rfl, rfl⟩ | ⟨i, p, ei, e1, e2, hp1, rfl, rfl⟩ <;>
      rcases hs.get hr' hb' with ⟨f1, f2, p', hp2, rfl, rfl⟩ | ⟨f1, f2, p', hp2, rfl, rfl⟩ | ⟨i', p', ei', f1, f2, hp2, rfl, rfl⟩
    · exact absurd hro (by simp [e1, f1])
    · exact absurd hro (by simp [e1, f1])
    · exact rw p hp1 p' (List.mem_of_getElem? hp2)
    · exact absurd hro (by simp [e1, f1])
    · exact absurd hro (by simp [e1, f1])
    · exact sym (h5 p' (List.mem_of_getElem? hp2) p hp1)
    · exact sym (rw p' hp2 p (List.mem_of_getElem? hp1))
    · exact h5 p (List.mem_of_getElem? hp1) p' hp2
    · obtain ⟨l1, f⟩ := List.getElem?_eq_some_iff.mp hp1
      obtain ⟨l2, f'⟩ := List.getElem?_eq_some_iff.mp hp2
      have hpw := List.pairwise_iff_getElem.mp h4
      rcases Nat.lt_trichotomy i i' with hl | hl | hl
      · have := hpw i i' l1 l2 hl; rwa [f, f'] at this
      · exact absurd (by rw [ei, ei', hl]) hne
      · have := hpw i' i l2 l1 hl; rw [f, f'] at this; exact sym this

omit [Kraken.Labels] in
/-- Other blocks may come. -/
theorem Regs.more (h : Regs x A new g) {new' : List (BitVec 64 × Nat)} (hs : ∀ c ∈ new, c ∈ new') : Regs x A new' g :=
  { h with get := fun r b n hr hb ↦ (h.get r b n hr hb).imp_right fun ⟨h1, h2⟩ ↦ ⟨h1, h2.imp_right fun ⟨c, hc, hp⟩ ↦ ⟨c, hs c hc, hp⟩⟩ }

omit [Kraken.Labels] in
/-- A byte of a region besides the frame. -/
theorem Regs.live (h : Regs x A new g) {r : Nat} {b : BitVec 64} {n : Nat} (hr : r ≠ 0) (hb : (A.regions g)[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    Live x new (b + BitVec.ofNat 64 i) := by
  rcases h.get r b n hr hb with ⟨-, -, -, -, h⟩ | ⟨-, ⟨-, -, h⟩ | ⟨c, hc, h⟩⟩
  · exact .inl (h i hi)
  · exact .inr (.inl (h i hi))
  · exact .inr (.inr ⟨c, hc, h.in_ hi⟩)

omit [Kraken.Labels] in
theorem Regs.frame (h : Regs x A new g) {b : BitVec 64} {n : Nat} (hb : (A.regions g)[0]? = some (b, n)) : b = g 17 ∧ n = x.F + 8 := by
  rw [Cut.regions_get, h.fr] at hb
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  exact ⟨hb.1.symm, hb.2.symm⟩

theorem Regs.noWrap (h : Regs x A new g) (hp : Hp x new d) {r : Nat} {b : BitVec 64} {n : Nat} (hr : r ≠ 0) (hb : (A.regions g)[r]? = some (b, n)) : NoWrap b n ∧ 0 < n := by
  rcases h.get r b n hr hb with ⟨-, -, h1, h2, -⟩ | ⟨-, ⟨h1, h2, -⟩ | ⟨c, hc, h⟩⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h.noWrap (hp.noWrap hc), h.choose_spec.2.2⟩

/-- A live byte besides the caller's read-only ones is outer memory. -/
theorem Ok.out (hx : Ok x) (hp : Hp x new d) {q : BitVec 64} (h : x.Wr q ∨ ∃ c ∈ new, InRange c.1 c.2 q) : x.Out q := by
  rcases h with h | ⟨c, hc, h⟩
  · rintro (hf | hr)
    · exact hx.wr q h (hx.fr hf)
    · exact (hx.rd q hr).2 (.inr h)
  · have := hx.base_off (hp.byte hc h).2
    rintro (hf | hr)
    · exact this.1 (.inl (hx.fr hf))
    · exact this.2 hr

/-- No live byte is on the stack. -/
theorem Ok.live_off (hx : Ok x) (hp : Hp x new d) {q : BitVec 64} (h : Live x new q) : ¬ scratchRet x.m0 x.S q := by
  rcases h with h | h | ⟨c, hc, h⟩
  · exact fun hs ↦ (hx.rd q h).2 (.inl hs)
  · exact hx.wr q h
  · exact fun hs ↦ (hx.base_off (hp.byte hc h).2).1 (.inl hs)

/-- **The regions of a cut are new ones**, all but the frame. -/
theorem Regs.fresh (h : Regs x A new g) (hx : Ok x) (hf : Fixed x.m0 x.F g) (hp : Hp x new d) : Fresh2 x.m0 d x.Out A g 1 := by
  intro r hr b n hb
  have hr0 : r ≠ 0 := by omega
  obtain ⟨hw, hn⟩ := h.noWrap hp hr0 hb
  refine ⟨fun i hi ↦ hp.live hx (h.live hr0 hb hi), hw, fun r2 b2 n2 hne hb2 hro ↦ ?_, fun hbo i hi ho ↦ ?_, fun hbo i hi ↦ .inl ?_⟩
  · by_cases h2 : r2 = 0
    · subst h2
      obtain ⟨rfl, rfl⟩ := h.frame hb2
      exact apart_of hn (by omega) fun i hi j hj e ↦ hx.live_off hp (h.live hr0 hb hi) (hx.fr (e ▸ (hx.frameB hf hj).1))
    · exact h.sep r r2 b n b2 n2 hr0 h2 (Ne.symm hne) hb hb2 hro
  · rcases h.get r b n hr0 hb with ⟨-, -, -, -, h⟩ | ⟨h, -⟩
    · exact ho (.inr (h i hi))
    · exact hbo h
  · rcases h.get r b n hr0 hb with ⟨h, -⟩ | ⟨-, ⟨-, -, h⟩ | ⟨c, hc, h⟩⟩
    · exact absurd hbo h
    · exact hx.out hp (.inl (h i hi))
    · exact hx.out hp (.inr ⟨c, hc, h.in_ hi⟩)

/-- The aligned slots of the frame. -/
theorem Regs.bounds (h : Regs x B new g) (hx : Ok x) (hf : Fixed x.m0 x.F g) {ret : BitVec 64} : ∀ q ∈ B.bounds, (q.1.eval (B.env g d ret)).toNat < q.2 := by
  intro q hq
  rcases h.bound q hq with ⟨o, rfl, ho⟩ | ⟨r, e, b, n, rfl, he, hr, hb⟩
  swap
  · show (((B.env g d ret).base r + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 (2 ^ e - 1)).toNat < 1
    have h2 : 2 ^ e < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) he
    rw [show (B.env g d ret).base r = b from Env.base_eq hr, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.and_two_pow_sub_one_eq_mod, hb]
    exact Nat.zero_lt_one
  have hb : (B.env g d ret).base 0 = g 17 := Env.base_eq (show (B.env g d ret).regions[0]? = some (g 17, x.F + 8) from by
    show (B.regions g)[0]? = _; rw [Cut.regions_get, h.fr]; rfl)
  have h1 := hx.fb hf
  have h2 := hx.al
  have h3 := hx.fal
  show (((B.env g d ret).base 0 + BitVec.ofInt 64 ((o : Nat) : Int)) &&& BitVec.ofNat 64 15).toNat < 1
  rw [hb, BitVec.ofInt_natCast, BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end

/-! ## The steps -/

section
variable [Host] {x : Fx} {k : Nat} {A B : Cut2} {new : List (BitVec 64 × Nat)} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A first cut**, from what the machine holds. -/
theorem HAt.start (hx : Ok x) (hf : Fixed x.m0 x.F g) (hp : Hp x new st.data) (hR : Regs x A new g) (hpc : st.pc = Host.addrOf (k + A.i)) (hv : A.vregs = [])
    (hr : ∀ p ∈ A.regs, st.data.regs.get64 p.1 = p.2.eval (A.envAt k g st.data))
    (hw : ∀ w ∈ A.words, ∀ i < w.n, st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval (A.envAt k g st.data)) i))
    (hl : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (ha : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hs : SameOutside x.m0.dmem st.data.dmem fun q ↦ scratch x.m0 x.S q ∨ x.Out q) (hP : P g st.data) : HAt x k A new P g st := by
  have hfr := hR.fresh hx hf hp
  have h0 : ∀ {b n}, (A.regions g)[0]? = some (b, n) → b = g 17 ∧ n = x.F + 8 := fun h ↦ hR.frame h
  have hb := hx.fb hf
  have hrsp := hx.rsp
  have hfm : ∀ q, x.Fr q → (st.data.dmem.get? q).isSome := fun q hq ↦ (hp.mapped (hx.st q (.inl (hx.fr hq))).1).2
  refine ⟨⟨hpc, hf, ⟨fun r b n h ↦ ?_, fun r b n h i hi ↦ ?_, fun r r' b b' n n' hro hne h h' ↦ ?_⟩, Cut2.match_of hr hw hl ha (by rw [hv]; simp) (hR.bounds hx hf), fun q hq hm ↦ ?_,
    hs.mono fun q hq ↦ ?_, fun r b n h hbo i hi ↦ ?_, fun r hbo b n h i hi ↦ ?_, trivial⟩, hp, hR, hP⟩
  · by_cases hr : r = 0
    · subst hr; obtain ⟨rfl, rfl⟩ := h0 h; omega
    · exact (hR.noWrap hp hr h).1
  · by_cases hr : r = 0
    · subst hr; obtain ⟨rfl, rfl⟩ := h0 h; exact hfm _ (hx.frameB hf hi).1
    · exact (hfr r (by omega) b n h).1 i hi
  · by_cases hr : r = 0
    · subst hr
      have := (hfr r' (by omega) b' n' h').2.2.1 0 b n hne h (.inr hro)
      unfold Apart at this; omega
    · have := (hfr r (by omega) b n h).2.2.1 r' b' n' (Ne.symm hne) h' (.inl hro)
      unfold Apart at this; omega
  · refine (hp.mapped fun hb ↦ ?_).2
    exact hq fun h ↦ h.elim (fun h ↦ (hx.base_off hb).1 (.inl (hx.fr h))) (hx.base_off hb).2
  · rcases hq with hq | hq
    · by_cases h : x.Fr q
      · refine .inl ⟨(0, 0, x.F), by rw [hR.dirty]; exact List.mem_singleton_self _, g 17, x.F + 8, by show (A.regions g)[0]? = _; rw [Cut.regions_get, hR.fr]; rfl, ?_⟩
        have := (hx.scr q).1 hq
        unfold Fx.Fr at h
        simp only; omega
      · exact .inr (.inr (.inl fun h' ↦ h'.elim h fun h' ↦ (hx.rd q h').2 (.inl (LibcWitness.scratch_scratchRet hq))))
    · exact .inr (.inr (.inl hq))
  · by_cases hr : r = 0
    · subst hr; obtain ⟨rfl, rfl⟩ := h0 h; exact fun ho ↦ ho (.inl (hx.frameB hf hi).1)
    · exact (hfr r (by omega) b n h).2.2.2.1 hbo i hi
  · by_cases hr : r = 0
    · subst hr; exact absurd hbo hR.lo.1
    · exact (hfr r (by omega) b n h).2.2.2.2 hbo i hi

/-- The facts of a cut replaced. -/
theorem HAt.imp (h : HAt x k A new P g st) (hq : P g st.data → P' g st.data) : HAt x k A new P' g st := { h with p := hq h.p }

/-- The bytes of a cut's frame below the return address. -/
theorem HAt.limF (h : HAt x k A new P g st) (hx : Ok x) {q : BitVec 64} (hq : InLim (A.envAt k g st.data) [(0, 0, x.F)] q) : scratch x.m0 x.S q ∧ x.Fr q := by
  obtain ⟨p, hp, bb, sz, hr, h1, h2⟩ := hq
  rw [List.mem_singleton] at hp
  subst hp
  obtain ⟨rfl, -⟩ := h.regs.frame hr
  have := hx.fb h.at2.fixed
  have := hx.room
  rw [hx.scr]
  unfold Fx.Fr
  simp only at h1 h2
  omega

omit [Host] in
theorem edgeC_spec {F : Nat} {σ : List (Nat × Sym)} {S : SState} {lim : List (Nat × Nat × Nat)} (h : edgeC F σ A B S lim = true) :
    edgeOkF 18 σ A B 1 S ((0, 0, F) :: lim) = true ∧ covered σ [] A B (0, 0, F) = true ∧ (∀ q ∈ lim, q.1 ∈ A.born ∧ q.2.2 ≤ sizeAt A.toCut q.1) ∧
      writesWithin S ((0, 0, F) :: lim) = true ∧ σ.all (fun q ↦ Nat.ble 18 q.1) = true := by
  simp only [edgeC, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, h3, ?_, ?_⟩ <;>
  · unfold edgeOkF at h1
    simp only [Bool.and_eq_true] at h1
    first | exact h1.1.1.2 | exact h1.1.1.1.1.1.1.1.1.2

/-- The bytes of a written range. -/
theorem HAt.limW (h : HAt x k A new P g st) {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q.1 ∈ A.born ∧ q.2.2 ≤ sizeAt A.toCut q.1) {q : BitVec 64}
    (hq : InLim (A.envAt k g st.data) lim q) : x.Wr q ∨ ∃ c ∈ new, InRange c.1 c.2 q := by
  obtain ⟨r, hr, bb, sz, hb, e1, e2⟩ := hq
  obtain ⟨h1, h2⟩ := hl r hr
  have hb : (A.regions g)[r.1]? = some (bb, sz) := hb
  rw [sizeAt_of hb] at h2
  have h0 : r.1 ≠ 0 := fun e ↦ h.regs.lo.1 (e ▸ h1)
  have hw := (h.regs.noWrap h.hp h0 hb).1
  unfold NoWrap at hw
  obtain ⟨o, ho, rfl⟩ := addr_of_range (b := bb) (a := q) (n := sz) (by omega) (by omega)
  rcases h.regs.get r.1 bb sz h0 hb with ⟨h, -⟩ | ⟨-, ⟨-, -, h⟩ | ⟨c, hc, h⟩⟩
  · exact absurd h1 h
  · exact .inl (h o ho)
  · exact .inr ⟨c, hc, h.in_ ho⟩

/-- **A leaf's memory**: the heap, and the bytes that it leaves. -/
theorem HAt.leaf (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S ((0, 0, x.F) :: lim) = true) (hl : ∀ q ∈ lim, q.1 ∈ A.born ∧ q.2.2 ≤ sizeAt A.toCut q.1) :
    Hp x new st'.data ∧ Same x new st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) lim) := by
  have hso := hm.sameOutside_within h.at2.wf hw
  have cases : ∀ {q}, InLim (A.envAt k g st.data) ((0, 0, x.F) :: lim) q → scratch x.m0 x.S q ∨ InLim (A.envAt k g st.data) lim q := fun {q} hq ↦
    (inLim_append.mp (show InLim (A.envAt k g st.data) ([(0, 0, x.F)] ++ lim) q from hq)).imp_left fun hq ↦ (h.limF hx hq).1
  obtain ⟨⟨σ, hh⟩, hdf⟩ := id h.hp
  refine ⟨⟨⟨σ, hh.write hx.st hso (hm.kept_ro h.at2.wf) (fun q hq ↦ ?_) fun _ ht ↦ (by cases ht)⟩, hm.df.trans hdf⟩, fun q hq hn ↦ hso q fun hq' ↦ ?_⟩
  · rcases cases hq with hq | hq
    · exact .inl (.inl (LibcWitness.scratch_scratchRet hq))
    · exact (h.limW hl hq).imp_left .inr
  · exact (cases hq').elim (fun hs ↦ hx.live_off h.hp hq (LibcWitness.scratch_scratchRet hs)) hn

/-- **A walk's leaf at the next cut.** -/
theorem HAt.edge (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : edgeC x.F σ A B S lim = true) (hR : Hp x new st'.data → Regs x B new (gOf σ (A.envAt k g st.data)))
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : Hp x new st'.data → Same x new st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) lim) → P' (gOf σ (A.envAt k g st.data)) st'.data) :
    HAt x k B new P' (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := edgeC_spec hok
  obtain ⟨hp, hs⟩ := h.leaf hx hm h4 h3
  have hf : Fixed x.m0 x.F (gOf σ (A.envAt k g st.data)) := h.at2.fixed.of_low fun j hj ↦ ChunkWalk.gOf_low h5 _ hj
  have hR := hR hp
  refine ⟨h.at2.nextFO hm hpc h1 (hR.fresh hx hf hp) hal (hR.bounds hx hf) (fun q hq ↦ ?_) trivial, hp, hR, hP hp hs⟩
  rcases hq with hq | hq
  · rw [h.regs.dirty] at hq
    rcases inLim_append.mp (show InLim (A.envAt k g st.data) ([(0, 0, x.F), (0, 0, x.F)] ++ lim) q from hq) with hq | hq
    · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (by simp [h2]) hq)
    · exact .inr (.inr (.inl (hx.out h.hp (h.limW h3 hq))))
  · exact hq.elim

/-- **What a leaf leaves of the caller's memory.** -/
theorem HAt.outside (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S ((0, 0, x.F) :: lim) = true) (hl : ∀ q ∈ lim, q.1 ∈ A.born ∧ q.2.2 ≤ sizeAt A.toCut q.1) :
    SameOutside x.m0.dmem st'.data.dmem (fun q ↦ x.σ0.own q ∨ scratch x.m0 x.S q ∨ x.Wr q ∨ (x.m0.dmem.get? q).isNone ∨ InRegions x.gv q) := by
  have hp := (h.leaf hx hm hw hl).1
  have h4 := h.at2.frame.trans (hm.sameOutside_within h.at2.wf hw)
  refine fun q hq ↦ ?_
  by_cases hb : HeapBase x.σ0 x.m0 x.gv q
  · exact absurd (hb.imp_right fun hb ↦ .inr (.inr hb)) hq
  by_cases hst : x.St q
  · have hwr : ¬ x.Wr q := fun h' ↦ hq (.inr (.inr (.inl h')))
    have hsr := hst.resolve_right hwr
    have hns : ¬ scratch x.m0 x.S q := fun h' ↦ hq (.inr (.inl h'))
    -- a byte of the return address
    have hfr : x.Fr q := by
      have h1 := (hx.scrR q).1 hsr
      have h2 := mt (hx.scr q).2 hns
      unfold Fx.Fr; omega
    have hF : ¬ InLim (A.envAt k g st.data) [(0, 0, x.F)] q := fun h' ↦ hns (h.limF hx h').1
    refine h4 q fun h' ↦ ?_
    rcases h' with (h' | h' | h' | h') | h'
    · exact hF (h.regs.dirty ▸ h')
    · exact h'.elim
    · exact h' (.inl hfr)
    · exact hb (.inr (.inl h'))
    · rcases inLim_append.mp (show InLim (A.envAt k g st.data) ([(0, 0, x.F)] ++ lim) q from h') with h' | h'
      · exact hF h'
      · exact hx.out h.hp (h.limW hl h') (.inl hfr)
  · exact hp.1.choose_spec.mem hb hst

/-- **The return**: the caller's registers, and the heap as at the last cut. -/
theorem HAt.leave (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt k g st.data))) {lim : List (Nat × Nat × Nat)} (hok : exitOk x.F A.toCut S a ((0, 0, x.F) :: lim) = true)
    (hl : (lim.all fun q ↦ A.born.contains q.1 && Nat.ble q.2.2 (sizeAt A.toCut q.1)) = true) :
    st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧ (∀ r, calleeSaved r = true → st'.data.regs.get64 r = x.m0.regs.get64 r) ∧ Hp x new st'.data ∧
      Same x new st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) lim) ∧
      SameOutside x.m0.dmem st'.data.dmem (fun q ↦ x.σ0.own q ∨ scratch x.m0 x.S q ∨ x.Wr q ∨ (x.m0.dmem.get? q).isNone ∨ InRegions x.gv q) := by
  simp only [List.all_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] at hl
  have hw : writesWithin S ((0, 0, x.F) :: lim) = true := by
    have := hok
    simp only [exitOk, Bool.and_eq_true] at this
    exact this.2
  obtain ⟨e1, e2, e3⟩ := h.at2.fixed.exit hm hpc hok
  obtain ⟨hp, hs⟩ := h.leaf hx hm hw hl
  exact ⟨e1, e2, e3, hp, hs, h.outside hx hm hw hl⟩

end

end

end ProverX64V3Clmul.Whir.Open.HeapWalk
