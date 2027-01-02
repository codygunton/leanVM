module

public import ProverX64V3Clmul.Whir.Chunks.Contract
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.Cfg.Div
public import ProverAsm.Runtime.X64.CallRule

/-!
# WHIR's jobs that fill a buffer: what the walks of their code share

A claim's walk goes through cuts (`Cut2`) of one shape (`Lay.cut`): region `0` is the frame with the return address, then come regions that the claim
only reads (`Lay.ro` at every cut, `rx` at one), and at most one region of the claim's own chunks, which it writes.

- `Ctx`, `Ok`: a claim of a job and what it finds at the trampoline's entry.
- `Lay`: what all cuts of one job have: the frame's size, the read-only regions, the labels, the words known in them.
- `Own`: the regions that a cut writes, of the claim's chunks or of its stack below the frame (`StReg`), such as large arrays of locals.
- `Regs`: the regions are bytes that the claim may use. It gives at once that a cut's regions are within the claim's footprint (`Regs.cutIn`) and that
  they are new regions of the next cut (`Regs.fresh`).
- `PB`: the facts of every cut: the direction flag, the job's words, the job's invariant, and the elements made since the chunk's start (`Grown`).
- `step`, `stepW`: an edge that writes the frame only; an edge that also writes elements.
- `enter`: the trampoline's entry. `leave`: its return.
-/

namespace ProverX64V3Clmul.Whir.ChunkWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks

@[expose] public section

/-- A claim `c` of the job `J`, entered at `m0` with `S` bytes of stack. -/
structure Ctx where
  J : ChunkJob
  c : Claim
  m0 : MachineData
  S : Nat

namespace Ctx

/-- The bytes that the claim may read. -/
def Rd (x : Ctx) (q : BitVec 64) : Prop := x.J.Reads q ∨ x.J.W x.c q ∨ scratchRet x.m0 x.S q

/-- The bytes that the claim may write. -/
def Wr (x : Ctx) (q : BitVec 64) : Prop := x.J.W x.c q ∨ scratchRet x.m0 x.S q

/-- The outer memory of the cuts: the buffer, and the stack below the frame of `F` bytes. -/
def Out (F : Nat) (x : Ctx) (q : BitVec 64) : Prop :=
  x.J.Out q ∨ ((rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat + F < (rspOf x.m0).toNat)

end Ctx

/-- **What a claim finds at the entry of a trampoline with a frame of `F` bytes**, and that the job's reads are mapped wherever its invariant holds. -/
structure Ok (F : Nat) (x : Ctx) : Prop where
  st : x.c.start < x.c.stop
  le : x.c.stop ≤ (x.J.n + x.J.w - 1) / x.J.w
  rdi : x.m0.regs.get64 .rdi = x.J.data
  rsi : (x.m0.regs.get64 .rsi).toNat = x.c.start
  rdx : (x.m0.regs.get64 .rdx).toNat = x.c.stop
  stk : StackOk x.m0 x.S
  room : F ≤ x.S
  rule : CallRule x.m0
  off : ChunkJob.Off x.J x.m0 x.S
  inv : x.J.ChunkInv x.m0.dmem
  ok : x.J.Ok
  mapped : ∀ d, x.J.ChunkInv d → ∀ q, x.J.Reads q → (d.get? q).isSome

/-- What a claim finds at the entry of its trampoline, from the calling rule and the entry's other facts. -/
theorem ok_of_rule {F : Nat} {x : Ctx} (hr : CallRule x.m0) (st : x.c.start < x.c.stop) (le : x.c.stop ≤ (x.J.n + x.J.w - 1) / x.J.w)
    (rdi : x.m0.regs.get64 .rdi = x.J.data) (rsi : (x.m0.regs.get64 .rsi).toNat = x.c.start) (rdx : (x.m0.regs.get64 .rdx).toNat = x.c.stop)
    (stk : StackOk x.m0 x.S) (room : F ≤ x.S) (off : ChunkJob.Off x.J x.m0 x.S) (inv : x.J.ChunkInv x.m0.dmem) (ok : x.J.Ok)
    (mapped : ∀ d, x.J.ChunkInv d → ∀ q, x.J.Reads q → (d.get? q).isSome) : Ok F x :=
  ⟨st, le, rdi, rsi, rdx, stk, room, hr, off, inv, ok, mapped⟩

/-- **What all cuts of a job's code have**: the frame's size, the read-only regions (a ghost for the base, and the size), the labels at regions' bases,
the words known in them, and `N`: the ghosts `18` to `N` stand for the job's own words. -/
structure Lay where
  F : Nat
  ro : List (Nat × Nat)
  labs : List (Label × Nat) := []
  words : List Write
  N : Nat

/-- A cut at directive `i`, with the read-only regions `rx` besides `L.ro`, and the regions `ws` that the claim writes: of its chunks, or of its stack
below the frame. -/
def Lay.cutL (L : Lay) (i : Nat) (rx ws : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym))
    (words : List Write) (aliases : List (Sym × Nat × Int) := []) (bounds : List (Sym × Nat) := []) : Cut2 where
  i := i
  rs := (17, L.F + 8) :: (L.ro ++ rx ++ ws)
  regs := regs
  vregs := vregs
  words := words ++ L.words
  bounds := bounds
  aliases := aliases
  ro := List.range' 1 (L.ro ++ rx).length
  dirty := [(0, 0, L.F)]
  born := List.range' ((L.ro ++ rx).length + 1) ws.length
  labels := L.labs

/-- The same with at most one region `w` that the claim writes. -/
abbrev Lay.cut (L : Lay) (i : Nat) (rx : List (Nat × Nat)) (w : Option (Nat × Nat)) (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym))
    (words : List Write) (aliases : List (Sym × Nat × Int) := []) (bounds : List (Sym × Nat) := []) : Cut2 :=
  L.cutL i rx w.toList regs vregs words aliases bounds

/-- The shape of `Lay.cutL`. -/
structure ShapeL (L : Lay) (rx ws : List (Nat × Nat)) (B : Cut2) : Prop where
  rs : B.rs = (17, L.F + 8) :: (L.ro ++ rx ++ ws)
  ro : B.ro = List.range' 1 (L.ro ++ rx).length
  dirty : B.dirty = [(0, 0, L.F)]
  born : B.born = List.range' ((L.ro ++ rx).length + 1) ws.length

/-- The shape of `Lay.cut`. -/
abbrev Shape (L : Lay) (rx : List (Nat × Nat)) (w : Option (Nat × Nat)) (B : Cut2) : Prop := ShapeL L rx w.toList B

/-- `n` bytes from `b` that the claim reads. -/
def RdReg (x : Ctx) (b : BitVec 64) (n : Nat) : Prop := NoWrap b n ∧ 0 < n ∧ ∀ i < n, x.J.Reads (b + BitVec.ofNat 64 i)

/-- `n` bytes from `b` of the claim's chunks. -/
def WrReg (x : Ctx) (b : BitVec 64) (n : Nat) : Prop := NoWrap b n ∧ 0 < n ∧ ∀ i < n, x.J.W x.c (b + BitVec.ofNat 64 i)

/-- `n` bytes from `b` of the claim's stack, below the frame of `F` bytes. -/
def StReg (F : Nat) (x : Ctx) (b : BitVec 64) (n : Nat) : Prop :=
  NoWrap b n ∧ 0 < n ∧ ∀ i < n, (rspOf x.m0).toNat - x.S ≤ (b + BitVec.ofNat 64 i).toNat ∧ (b + BitVec.ofNat 64 i).toNat + F < (rspOf x.m0).toNat

/-- **The regions `ws` are the claim's to write**, and apart from each other. -/
structure Own (F : Nat) (x : Ctx) (ws : List (Nat × Nat)) (g : Nat → BitVec 64) : Prop where
  own : ∀ p ∈ ws, WrReg x (g p.1) p.2 ∨ StReg F x (g p.1) p.2
  sep : ws.Pairwise fun p q ↦ Apart (g p.1) p.2 (g q.1) q.2

/-- **The regions of a cut are bytes that the claim may use.** -/
structure Regs (x : Ctx) (L : Lay) (rx ws : List (Nat × Nat)) (g : Nat → BitVec 64) : Prop where
  ro : ∀ p ∈ L.ro ++ rx, RdReg x (g p.1) p.2
  ws : Own L.F x ws g

/-- The job's words `G`: the bases of the regions of every cut are bytes that the claim reads. -/
def ConOk (x : Ctx) (L : Lay) (G : Nat → BitVec 64) : Prop := ∀ p ∈ L.ro, 18 ≤ p.1 ∧ p.1 < L.N ∧ RdReg x (G p.1) p.2

/-- **The facts of every cut**, `dT` the memory at the chunk's start, `a` to `b` the elements made since, and `Q` what the cut says of its ghosts. -/
structure PB (x : Ctx) (N : Nat) (G : Nat → BitVec 64) (dT : DataMem) (a b : Nat) (Q : (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64)
    (d : MachineData) : Prop where
  df : d.df = false
  con : ∀ j, 18 ≤ j → j < N → g j = G j
  ab : a ≤ b
  bn : b ≤ x.J.n
  inv0 : x.J.ChunkInv dT
  inv : x.J.ChunkInv d.dmem
  grown : x.J.Grown x.m0 x.S a b dT d.dmem
  q : Q g

/-- No heap part. -/
def noH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- **The check of an edge that writes the frame only**, and sets ghosts from `L.N` on. -/
def edgeB (L : Lay) (σ : List (Nat × Sym)) (A B : Cut2) (S : SState) : Bool :=
  edgeOkF 18 σ A B 1 S [(0, 0, L.F)] && σ.all (fun q ↦ Nat.ble L.N q.1) && covered σ [] A B (0, 0, L.F)

/-- **The check of an edge that also writes the `n` bytes of region `r`.** -/
def edgeW (L : Lay) (σ : List (Nat × Sym)) (A B : Cut2) (S : SState) (r n : Nat) : Bool :=
  edgeOkF 18 σ A B 1 S [(0, 0, L.F), (r, 0, n)] && σ.all (fun q ↦ Nat.ble L.N q.1) && covered σ [] A B (0, 0, L.F)

/-- A cut's own regions, whole. -/
def ownLim (L : Lay) (rx ws : List (Nat × Nat)) : List (Nat × Nat × Nat) := (ws.zipIdx ((L.ro ++ rx).length + 1)).map fun p ↦ (p.2, 0, p.1.2)

/-- **The check of an edge that writes the frame and the cut's own regions.** -/
def edgeS (L : Lay) (rx ws : List (Nat × Nat)) (σ : List (Nat × Sym)) (A B : Cut2) (S : SState) : Bool :=
  edgeOkF 18 σ A B 1 S ((0, 0, L.F) :: ownLim L rx ws) && σ.all (fun q ↦ Nat.ble L.N q.1) && covered σ [] A B (0, 0, L.F)

/-- The regions `ws` are of the claim's stack, apart from each other. -/
def StOwn (F : Nat) (x : Ctx) (ws : List (Nat × Nat)) (g : Nat → BitVec 64) : Prop :=
  (∀ p ∈ ws, StReg F x (g p.1) p.2) ∧ ws.Pairwise fun p q ↦ Apart (g p.1) p.2 (g q.1) q.2

end

public section

/-! ## Arithmetic of the frame -/

variable {F : Nat} {x : Ctx} {L : Lay}

theorem toNat_sub {a : BitVec 64} {n : Nat} (h : n ≤ a.toNat) : (a - BitVec.ofNat 64 n).toNat = a.toNat - n := by
  have := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem Ok.rsp (h : Ok F x) : x.S ≤ (rspOf x.m0).toNat ∧ (rspOf x.m0).toNat + 8 ≤ 2 ^ 64 := ⟨h.stk.1, h.stk.2.1⟩

theorem Ok.scr (h : Ok F x) (q : BitVec 64) :
    scratch x.m0 x.S q ↔ (rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (rspOf x.m0).toNat := by
  have h1 := h.rsp
  unfold scratch
  rw [inRange_iff (by rw [toNat_sub h1.1]; omega), toNat_sub h1.1]
  omega

theorem Ok.scrR (h : Ok F x) (q : BitVec 64) :
    scratchRet x.m0 x.S q ↔ (rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (rspOf x.m0).toNat + 8 := by
  have h1 := h.rsp
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub h1.1]; omega), toNat_sub h1.1]
  omega

/-- The frame's base. -/
theorem Ok.fb (h : Ok F x) {g : Nat → BitVec 64} (hf : Fixed x.m0 F g) : (g 17).toNat + F = (rspOf x.m0).toNat := by
  have hb := congrArg BitVec.toNat hf.base
  have hr := h.room
  have h1 := h.rsp
  have := (rspOf x.m0).isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : F < 2 ^ 64)] at hb
  have := (g 17).isLt
  omega

theorem toNat_off {a : BitVec 64} {n i : Nat} (h : NoWrap a n) (hi : i < n) : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  unfold NoWrap at h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]

/-- A frame byte is one of the claim's stack. -/
theorem Ok.frameB (h : Ok F x) {g : Nat → BitVec 64} (hf : Fixed x.m0 F g) {i : Nat} (hi : i < F + 8) :
    scratchRet x.m0 x.S (g 17 + BitVec.ofNat 64 i) ∧ (g 17 + BitVec.ofNat 64 i).toNat = (g 17).toNat + i := by
  have hb := h.fb hf
  have hr := h.room
  have h1 := h.rsp
  have e := toNat_off (a := g 17) (n := F + 8) (by unfold NoWrap; omega) hi
  exact ⟨(h.scrR _).2 (by rw [e]; omega), e⟩

/-- Two ranges with no common byte are apart. -/
theorem apart_of {a b : BitVec 64} {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (h : ∀ i < n, ∀ j < m, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) : Apart a n b m := by
  refine Classical.byContradiction fun hc ↦ ?_
  obtain ⟨q, h1, h2⟩ := common_of_not_apart hn hm hc
  obtain ⟨i, hi, e1⟩ := addr_of_range h1.1 h1.2
  obtain ⟨j, hj, e2⟩ := addr_of_range h2.1 h2.2
  exact h i hi j hj (e1.symm.trans e2)

/-! ## The regions of a cut -/

variable {rx ws : List (Nat × Nat)} {w : Option (Nat × Nat)} {B : Cut2} {g : Nat → BitVec 64}

theorem Lay.cutL_shape (L : Lay) (i : Nat) (rx ws : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym)) (words : List Write)
    (al : List (Sym × Nat × Int)) (bd : List (Sym × Nat)) : ShapeL L rx ws (L.cutL i rx ws regs vregs words al bd) := ⟨rfl, rfl, rfl, rfl⟩

theorem Lay.cut_shape (L : Lay) (i : Nat) (rx : List (Nat × Nat)) (w : Option (Nat × Nat)) (regs : List (Reg64 × Sym))
    (vregs : List (RegMm × List Sym)) (words : List Write) (al : List (Sym × Nat × Int)) (bd : List (Sym × Nat)) :
    Shape L rx w (L.cut i rx w regs vregs words al bd) := ⟨rfl, rfl, rfl, rfl⟩

theorem StOwn.own {F : Nat} (h : StOwn F x ws g) : Own F x ws g := ⟨fun p hp ↦ .inr (h.1 p hp), h.2⟩

theorem StOwn.congr {F : Nat} (h : StOwn F x ws g) {g' : Nat → BitVec 64} (e : ∀ p ∈ ws, g' p.1 = g p.1) : StOwn F x ws g' :=
  ⟨fun p hp ↦ by rw [e p hp]; exact h.1 p hp, h.2.imp_of_mem fun hp hq h ↦ by rw [e _ hp, e _ hq]; exact h⟩

/-- No region, or one of the claim's chunks. -/
theorem Own.of_opt {F : Nat} (h : ∀ p ∈ w, WrReg x (g p.1) p.2) : Own F x w.toList g :=
  ⟨fun p hp ↦ .inl (h p (Option.mem_toList.mp hp)), by cases w <;> simp⟩

/-- **A region of a cut** is the frame, bytes that are read, or a region that the claim writes. -/
theorem ShapeL.regions (hs : ShapeL L rx ws B) {r : Nat} {b : BitVec 64} {n : Nat} (hb : (B.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ r ∉ B.ro ∧ r ∉ B.born ∧ b = g 17 ∧ n = L.F + 8) ∨
      (r ≠ 0 ∧ r ∈ B.ro ∧ r ∉ B.born ∧ ∃ p ∈ L.ro ++ rx, b = g p.1 ∧ n = p.2) ∨
      (∃ i, r = (L.ro ++ rx).length + 1 + i ∧ r ∉ B.ro ∧ r ∈ B.born ∧ ∃ p, ws[i]? = some p ∧ b = g p.1 ∧ n = p.2) := by
  rw [Cut.regions_get, hs.rs] at hb
  obtain ⟨⟨j, n'⟩, hq, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [hs.ro, hs.born]
  generalize hl : L.ro ++ rx = l at hq ⊢
  cases r with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact .inl ⟨rfl, by simp, by simp, rfl, rfl⟩
  | succ r =>
    rw [List.getElem?_cons_succ] at hq
    by_cases hr : r < l.length
    · rw [List.getElem?_append_left hr] at hq
      exact .inr (.inl ⟨by omega, by simp; omega, by simp; omega, (j, n'), List.mem_of_getElem? hq, rfl, rfl⟩)
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hr)] at hq
      have h0 := (List.getElem?_eq_some_iff.mp hq).1
      exact .inr (.inr ⟨r - l.length, by omega, by simp; omega, by simp; omega, (j, n'), hq, rfl, rfl⟩)

/-- The same with at most one region that the claim writes. -/
theorem Shape.regions (hs : Shape L rx w B) {r : Nat} {b : BitVec 64} {n : Nat} (hb : (B.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ r ∉ B.ro ∧ r ∉ B.born ∧ b = g 17 ∧ n = L.F + 8) ∨
      (r ≠ 0 ∧ r ∈ B.ro ∧ r ∉ B.born ∧ ∃ p ∈ L.ro ++ rx, b = g p.1 ∧ n = p.2) ∨
      (r = (L.ro ++ rx).length + 1 ∧ r ∉ B.ro ∧ r ∈ B.born ∧ ∃ p ∈ w, b = g p.1 ∧ n = p.2) := by
  rcases ShapeL.regions hs hb with h | h | ⟨i, h1, h2, h3, p, hp, h4⟩
  · exact .inl h
  · exact .inr (.inl h)
  · cases w with
    | none => simp at hp
    | some q =>
      have hi := (List.getElem?_eq_some_iff.mp hp).1
      simp only [Option.toList_some, List.length_singleton] at hi
      obtain rfl : i = 0 := by omega
      exact .inr (.inr ⟨h1, h2, h3, p, by simpa using hp, h4⟩)

/-- A byte of a region that the claim writes: of its chunks, or of its stack below the frame. -/
theorem Own.byte (h : Own L.F x ws g) {p : Nat × Nat} (hp : p ∈ ws) {i : Nat} (hi : i < p.2) :
    x.J.W x.c (g p.1 + BitVec.ofNat 64 i) ∨ (rspOf x.m0).toNat - x.S ≤ (g p.1 + BitVec.ofNat 64 i).toNat ∧
      (g p.1 + BitVec.ofNat 64 i).toNat + L.F < (rspOf x.m0).toNat :=
  (h.own p hp).imp (fun h ↦ h.2.2 i hi) fun h ↦ h.2.2 i hi

theorem Own.size (h : Own L.F x ws g) {p : Nat × Nat} (hp : p ∈ ws) : NoWrap (g p.1) p.2 ∧ 0 < p.2 :=
  (h.own p hp).elim (fun h ↦ ⟨h.1, h.2.1⟩) fun h ↦ ⟨h.1, h.2.1⟩

theorem Own.out (h : Own L.F x ws g) {p : Nat × Nat} (hp : p ∈ ws) {i : Nat} (hi : i < p.2) : x.Out L.F (g p.1 + BitVec.ofNat 64 i) :=
  (h.byte hp hi).imp_left ChunkJob.W.out

/-- **A cut's regions are within what the claim may read and write.** -/
theorem Regs.cutIn (h : Ok L.F x) (hf : Fixed x.m0 L.F g) (hs : ShapeL L rx ws B) (hr : Regs x L rx ws g) : B.In x.Rd x.Wr g := by
  intro r b n hb i hi
  rcases hs.regions hb with ⟨-, -, -, rfl, rfl⟩ | ⟨-, hro, -, p, hp, rfl, rfl⟩ | ⟨j, -, -, -, p, hp, rfl, rfl⟩
  · have := (h.frameB hf hi).1
    exact ⟨.inr (.inr this), fun _ ↦ .inr this⟩
  · exact ⟨.inl ((hr.ro p hp).2.2 i hi), fun hn ↦ absurd hro hn⟩
  · rcases hr.ws.byte (List.mem_of_getElem? hp) hi with this | ⟨h1, h2⟩
    · exact ⟨.inr (.inl this), fun _ ↦ .inl this⟩
    · have : scratchRet x.m0 x.S (g p.1 + BitVec.ofNat 64 i) := (h.scrR _).2 ⟨h1, by omega⟩
      exact ⟨.inr (.inr this), fun _ ↦ .inr this⟩

/-- **The regions of a cut are new ones**, all but the frame: mapped, not wrapping around, the frame and the claim's regions apart from the others. -/
theorem Regs.fresh (h : Ok L.F x) (hf : Fixed x.m0 L.F g) (hs : ShapeL L rx ws B) (hr : Regs x L rx ws g) {d : MachineData}
    (hi : x.J.ChunkInv d.dmem) (hk : Kept x.m0.dmem d.dmem) : Fresh2 x.m0 d (x.Out L.F) B g 1 := by
  have hrsp := h.rsp
  have hfr : ∀ p ∈ L.ro ++ rx, ∀ i < L.F + 8, ∀ j < p.2, g 17 + BitVec.ofNat 64 i ≠ g p.1 + BitVec.ofNat 64 j := fun p hp i hi j hj e ↦
    h.off _ (h.frameB hf hi).1 (.inl (e ▸ (hr.ro p hp).2.2 j hj))
  have hfw : ∀ p ∈ ws, ∀ i < L.F + 8, ∀ j < p.2, g 17 + BitVec.ofNat 64 i ≠ g p.1 + BitVec.ofNat 64 j := fun p hp i hi j hj e ↦ by
    rcases hr.ws.byte hp hj with hw | ⟨-, h2⟩
    · exact h.off _ (h.frameB hf hi).1 (.inr (e ▸ hw.out))
    · have := (h.frameB hf hi).2
      have hb := h.fb hf
      rw [e] at this; omega
  have hrw : ∀ p ∈ L.ro ++ rx, ∀ p' ∈ ws, ∀ i < p.2, ∀ j < p'.2, g p.1 + BitVec.ofNat 64 i ≠ g p'.1 + BitVec.ofNat 64 j :=
    fun p hp p' hp' i hi' j hj e ↦ by
      rcases hr.ws.byte hp' hj with hw | ⟨h1, h2⟩
      · exact hi.apart _ hw.out (e ▸ (hr.ro p hp).2.2 i hi')
      · exact h.off _ ((h.scrR _).2 ⟨h1, by omega⟩) (.inl (e ▸ (hr.ro p hp).2.2 i hi'))
  intro r hr1 b n hb
  rcases hs.regions hb with ⟨h0, -⟩ | ⟨-, hro, hbo, p, hp, rfl, rfl⟩ | ⟨i1, er, hro, hbo, p, hp, rfl, rfl⟩
  · omega
  · obtain ⟨hw, hn, hR⟩ := hr.ro p hp
    refine ⟨fun i hi' ↦ h.mapped _ hi _ (hR i hi'), hw, fun r2 b2 n2 hne hb2 hor ↦ ?_, fun _ i hi' ho ↦ ?_, fun hm ↦ absurd hm hbo⟩
    · rcases hs.regions hb2 with ⟨-, -, -, rfl, rfl⟩ | ⟨-, hro2, -⟩ | ⟨_, -, -, -, p', hp', rfl, rfl⟩
      · exact apart_of hn (by omega) fun i hi1 j hj ↦ (hfr p hp j hj i hi1).symm
      · exact absurd hor (by simp [hro, hro2])
      · exact apart_of hn (hr.ws.size (List.mem_of_getElem? hp')).2 (hrw p hp p' (List.mem_of_getElem? hp'))
    · rcases ho with ho | ⟨h1, h2⟩
      · exact hi.apart _ ho (hR i hi')
      · exact h.off _ ((h.scrR _).2 ⟨h1, by omega⟩) (.inl (hR i hi'))
  · have hp0 := List.mem_of_getElem? hp
    obtain ⟨hw, hn⟩ := hr.ws.size hp0
    refine ⟨fun i hi' ↦ ?_, hw, fun r2 b2 n2 hne hb2 hor ↦ ?_, fun hm ↦ absurd hbo hm, fun _ i hi' ↦ .inl (hr.ws.out hp0 hi')⟩
    · rcases hr.ws.byte hp0 hi' with hW | ⟨h1, h2⟩
      · have := hi.mapped _ hW.out
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
      · obtain ⟨o, ho, e⟩ := addr_of_range (b := rspOf x.m0 - BitVec.ofNat 64 x.S) (n := x.S + 8) (a := g p.1 + BitVec.ofNat 64 i)
          (by rw [toNat_sub hrsp.1]; exact h1) (by rw [toNat_sub hrsp.1]; omega)
        rw [e]; exact hk _ (h.stk.2.2 o ho)
    · rcases hs.regions hb2 with ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, -, p', hp', rfl, rfl⟩ | ⟨i2, e2, -, -, p', hp', rfl, rfl⟩
      · exact apart_of hn (by omega) fun i hi1 j hj ↦ (hfw p hp0 j hj i hi1).symm
      · exact apart_of hn (hr.ro p' hp').2.1 fun i hi1 j hj ↦ (hrw p' hp' p hp0 j hj i hi1).symm
      · obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp hp
        obtain ⟨l2, e2'⟩ := List.getElem?_eq_some_iff.mp hp'
        have hs := List.pairwise_iff_getElem.mp hr.ws.sep
        rcases Nat.lt_trichotomy i1 i2 with hlt | rfl | hlt
        · have := hs i1 i2 l1 l2 hlt; rwa [e1, e2'] at this
        · exact absurd (e2.trans er.symm) hne
        · have := hs i2 i1 l2 l1 hlt; rw [e1, e2'] at this; exact this.symm

end

/-! ## The steps -/

public section

theorem lookup_none {σ : List (Nat × Sym)} {N : Nat} (hσ : σ.all (fun q ↦ Nat.ble N q.1) = true) {j : Nat} (hj : j < N) : σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    rw [List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hσ
    rw [List.lookup_cons, show (j == q.1) = false from beq_eq_false_iff_ne.mpr (by omega)]
    exact ih hσ.2

/-- A ghost below those that an edge sets keeps its value. -/
theorem gOf_low [Kraken.Labels] {σ : List (Nat × Sym)} {N : Nat} (hσ : σ.all (fun q ↦ Nat.ble N q.1) = true) (env : Env) {j : Nat} (hj : j < N) :
    gOf σ env j = env.vars j := by
  show ((σ.lookup j).getD (.var j)).eval env = _
  rw [lookup_none hσ hj]
  rfl

/-- The writes of an edge's leaf. -/
theorem edgeOkF_lim {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState} {lim : List (Nat × Nat × Nat)} (h : edgeOkF 18 σ A B p S lim = true) :
    writesWithin S lim = true := by
  unfold edgeOkF at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2

/-- An edge that writes the frame only is one that may write more. -/
theorem edgeS_of {L : Lay} {rx ws : List (Nat × Nat)} {σ : List (Nat × Sym)} {A B : Cut2} {S : SState} (h : edgeB L σ A B S = true) :
    edgeS L rx ws σ A B S = true := by
  simp only [edgeB, edgeS, Bool.and_eq_true] at h ⊢
  refine ⟨⟨?_, h.1.2⟩, h.2⟩
  have h := h.1.1
  unfold edgeOkF at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨⟨⟨h.1.1.1, ?_⟩, h.1.2⟩, h.2⟩
  have h := h.1.1.2
  unfold writesWithin at h ⊢
  rw [List.all_eq_true] at h ⊢
  exact fun w hw ↦ by
    have := h w hw
    simp only [List.any_cons, List.any_nil, Bool.or_false] at this
    rw [List.any_cons, this]; rfl

section
variable {J : ChunkJob} {m : MachineData} {S a b : Nat} {d d' : DataMem}

/-- Writes to the claim's stack make no element. -/
theorem grown_frame (a : Nat) (hs : SameOutside d d' (scratch m S)) (hk : Kept d d') : J.Grown m S a a d d' :=
  ⟨fun _ h h' ↦ absurd h' (by omega), fun p hp _ ↦ hs p hp, hk⟩

end

variable [Host] {x : Ctx} {L : Lay} {k : Nat} {A B : Cut2} {rxA rx wsA ws : List (Nat × Nat)} {wA w : Option (Nat × Nat)} {G : Nat → BitVec 64}
  {dT : DataMem} {a b b' : Nat} {Q Q' : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

omit [Host] in
/-- **The regions of a cut**, from those of every cut and its own. -/
theorem regs_of (hC : ConOk x L G) (hc : ∀ j, 18 ≤ j → j < L.N → g j = G j) (hx : ∀ p ∈ rx, RdReg x (g p.1) p.2)
    (hw : Own L.F x ws g) : Regs x L rx ws g :=
  ⟨fun p hp ↦ (List.mem_append.mp hp).elim (fun hp ↦ by obtain ⟨h1, h2, h3⟩ := hC p hp; rw [hc _ h1 h2]; exact h3) (hx p), hw⟩

/-- The bytes of the frame are the claim's stack. -/
theorem Ok.limF (h : Ok L.F x) (hA : ShapeL L rxA wsA A) (hf : Fixed x.m0 L.F g) {q : BitVec 64} (hq : InLim (A.envAt k g st.data) [(0, 0, L.F)] q) :
    scratch x.m0 x.S q := by
  obtain ⟨p, hp, bb, sz, hr, h1, h2⟩ := hq
  rw [List.mem_singleton] at hp
  subst hp
  have hr : (A.regions g)[0]? = some (bb, sz) := hr
  rw [Cut.regions_get, hA.rs] at hr
  simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, -⟩ := hr
  have hb := h.fb hf
  have := h.room
  rw [h.scr]
  simp only at h1 h2
  omega

/-- **An edge between two cuts of a job**, with the elements that its leaf made, and `M` what the cut `B` says of memory besides. -/
theorem stepM (h : Ok L.F x) (hC : ConOk x L G) {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k x.m0 L.F (x.Out L.F) noH A P g st)
    (hP : PB x L.N G dT a b Q g st.data) (hsB : ShapeL L rx ws B)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOkF 18 σ A B 1 S lim = true) (hσ : σ.all (fun q ↦ Nat.ble L.N q.1) = true)
    (hcov : ∀ q, InLim (A.envAt k g st.data) (A.dirty ++ lim) q →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty q ∨ x.Out L.F q)
    (hbb : b ≤ b') (hbn : b' ≤ x.J.n) (hg : x.J.Grown x.m0 x.S b b' st.data.dmem st'.data.dmem)
    (hx : ∀ p ∈ rx, RdReg x (gOf σ (A.envAt k g st.data) p.1) p.2) (hw : Own L.F x ws (gOf σ (A.envAt k g st.data)))
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data))) {M : (Nat → BitVec 64) → DataMem → Prop} (hM : M (gOf σ (A.envAt k g st.data)) st'.data.dmem) :
    At2 k x.m0 L.F (x.Out L.F) noH B (fun g d ↦ PB x L.N G dT a b' Q' g d ∧ M g d.dmem) (gOf σ (A.envAt k g st.data)) st' := by
  have hc : ∀ j, 18 ≤ j → j < L.N → gOf σ (A.envAt k g st.data) j = G j := fun j h1 h2 ↦ (gOf_low hσ _ h2).trans (hP.con j h1 h2)
  have hi : x.J.ChunkInv st'.data.dmem := hg.inv h.ok hP.inv h.off hbn
  have h18 : σ.all (fun q ↦ Nat.ble 18 q.1) = true := by
    unfold edgeOkF at hok
    simp only [Bool.and_eq_true] at hok
    exact hok.1.1.1.1.1.1.1.1.2
  have hf : Fixed x.m0 L.F (gOf σ (A.envAt k g st.data)) := hA.fixed.of_low fun j hj ↦ gOf_low h18 _ hj
  refine hA.nextFO hm hpc hok ((regs_of hC hc hx hw).fresh h hf hsB hi fun q hq ↦ hg.kept q (hA.kept q hq)) hal hbd (fun q hq ↦ ?_)
    ⟨⟨hm.df.trans hP.df, hc, Nat.le_trans hP.ab hbb, hbn, hP.inv0, hi, hP.grown.trans h.ok hP.inv0 h.off hg hP.ab hbb hbn, hQ⟩, hM⟩
  rcases hq with hq | hq
  · exact (hcov q hq).imp_right fun h ↦ .inr (.inl h)
  · exact hq.elim

/-- The facts of a cut without those of memory. -/
theorem forget {P P' : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k x.m0 L.F (x.Out L.F) noH A P g st) (h : P' g st.data) :
    At2 k x.m0 L.F (x.Out L.F) noH A P' g st := ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, h⟩

/-- **An edge between two cuts of a job**, with the elements that its leaf made. -/
theorem stepG (h : Ok L.F x) (hC : ConOk x L G) (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G dT a b Q) g st) (hsB : Shape L rx w B)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOkF 18 σ A B 1 S lim = true) (hσ : σ.all (fun q ↦ Nat.ble L.N q.1) = true)
    (hcov : ∀ q, InLim (A.envAt k g st.data) (A.dirty ++ lim) q →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty q ∨ x.J.Out q)
    (hbb : b ≤ b') (hbn : b' ≤ x.J.n) (hg : x.J.Grown x.m0 x.S b b' st.data.dmem st'.data.dmem)
    (hx : ∀ p ∈ rx, RdReg x (gOf σ (A.envAt k g st.data) p.1) p.2) (hw : ∀ p ∈ w, WrReg x (gOf σ (A.envAt k g st.data) p.1) p.2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data))) :
    At2 k x.m0 L.F (x.Out L.F) noH B (PB x L.N G dT a b' Q') (gOf σ (A.envAt k g st.data)) st' :=
  have hB := stepM h hC hA hA.p hsB hm hpc hok hσ (fun q hq ↦ (hcov q hq).imp_right .inl) hbb hbn hg hx (.of_opt hw) hal hbd hQ
    (M := fun _ _ ↦ True) trivial
  forget hB hB.p.1

/-- **An edge that writes the frame only.** -/
theorem step (h : Ok L.F x) (hC : ConOk x L G) (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G dT a b Q) g st) (hsA : Shape L rxA wA A)
    (hsB : Shape L rx w B) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} (hok : edgeB L σ A B S = true)
    (hx : ∀ p ∈ rx, RdReg x (gOf σ (A.envAt k g st.data) p.1) p.2) (hw : ∀ p ∈ w, WrReg x (gOf σ (A.envAt k g st.data) p.1) p.2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data))) :
    At2 k x.m0 L.F (x.Out L.F) noH B (PB x L.N G dT a b Q') (gOf σ (A.envAt k g st.data)) st' := by
  simp only [edgeB, Bool.and_eq_true] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  have hlim : writesWithin S [(0, 0, L.F)] = true := by
    unfold edgeOkF at h1
    simp only [Bool.and_eq_true] at h1
    exact h1.1.1.2
  refine stepG h hC hA hsB hm hpc h1 h2 (fun q hq ↦ .inl ?_) (Nat.le_refl _) hA.p.bn
    (grown_frame _ ((hm.sameOutside_within hA.wf hlim).mono fun q hq ↦ h.limF hsA hA.fixed hq) (hm.kept_ro hA.wf)) hx hw hal hbd hQ
  rw [hsA.dirty] at hq
  exact covered_all (ex := []) (fun _ _ ↦ rfl) (l := [(0, 0, L.F), (0, 0, L.F)]) (by simp [h3]) hq

/-- **An edge that writes the frame and the elements `b` to `b'`**, the bytes of the cut's own region. -/
theorem stepW (h : Ok L.F x) (hC : ConOk x L G) (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G dT a b Q) g st) {j n r : Nat}
    (hsA : Shape L rxA (some (j, n)) A) (hr : r = (L.ro ++ rxA).length + 1)
    (hsB : Shape L rx w B) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} (hok : edgeW L σ A B S r n = true) (hbb : b ≤ b') (hbn : b' ≤ x.J.n)
    (hj : g j = x.J.base + BitVec.ofNat 64 (x.J.sz * b)) (hn : n = x.J.sz * (b' - b)) (hW : ∀ i < n, x.J.W x.c (g j + BitVec.ofNat 64 i))
    (hnew : ∀ i < n, st'.data.dmem.get? (g j + BitVec.ofNat 64 i) = some (x.J.new st.data.dmem (b + i / x.J.sz) (i % x.J.sz)))
    (hx : ∀ p ∈ rx, RdReg x (gOf σ (A.envAt k g st.data) p.1) p.2) (hw : ∀ p ∈ w, WrReg x (gOf σ (A.envAt k g st.data) p.1) p.2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data))) :
    At2 k x.m0 L.F (x.Out L.F) noH B (PB x L.N G dT a b' Q') (gOf σ (A.envAt k g st.data)) st' := by
  simp only [edgeW, Bool.and_eq_true] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  have hlim : writesWithin S [(0, 0, L.F), (r, 0, n)] = true := by
    unfold edgeOkF at h1
    simp only [Bool.and_eq_true] at h1
    exact h1.1.1.2
  have hf := h.inv.fits
  have hs := h.ok.size
  have hsn : x.J.sz * b + n ≤ x.J.sz * x.J.n := by
    rw [hn, ← Nat.mul_add, Nat.add_sub_cancel' hbb]; exact Nat.mul_le_mul_left _ hbn
  -- the region's place among the cut's
  have hreg : ∀ bb sz, (A.envAt k g st.data).regions[r]? = some (bb, sz) → bb = g j ∧ sz = n := fun bb sz hb ↦ by
    rcases hsA.regions (g := g) hb with ⟨h0, -⟩ | ⟨-, hro, -⟩ | ⟨-, -, -, p, hp, rfl, rfl⟩
    · omega
    · rw [hsA.ro] at hro; rw [List.length_append] at hr; simp at hro; omega
    · cases hp; exact ⟨rfl, rfl⟩
  have hnw : (g j).toNat = x.J.base.toNat + x.J.sz * b := by
    rw [hj, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hinW : ∀ q, InLim (A.envAt k g st.data) [(r, 0, n)] q → ∃ i < n, q = g j + BitVec.ofNat 64 i := fun q hq ↦ by
    obtain ⟨p, hp, bb, sz, hb, e1, e2⟩ := hq
    rw [List.mem_singleton] at hp
    subst hp
    obtain ⟨rfl, rfl⟩ := hreg _ _ hb
    exact addr_of_range (by simpa using e1) (by simpa using e2)
  have hso := hm.sameOutside_within hA.wf hlim
  have hg : x.J.Grown x.m0 x.S b b' st.data.dmem st'.data.dmem := by
    refine ⟨fun e h1 h2 i hi ↦ ?_, fun q hq hq' ↦ hso q fun hl ↦ ?_, hm.kept_ro hA.wf⟩
    · have hlt : x.J.sz * (e - b) + i < n := by
        have : x.J.sz * (e - b) + x.J.sz ≤ n := by rw [hn, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      have := hnew _ hlt
      rw [hj, add_ofNat_add, ← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' h1, Nat.mul_add_div hs, Nat.div_eq_of_lt hi, Nat.add_zero,
        Nat.add_sub_cancel' h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hi] at this
      exact this
    · rcases inLim_append.mp (show InLim (A.envAt k g st.data) ([(0, 0, L.F)] ++ [(r, 0, n)]) q from hl) with hl | hl
      · exact hq (h.limF hsA hA.fixed hl)
      · obtain ⟨i, hi, rfl⟩ := hinW q hl
        apply hq'
        have hm' : x.J.sz * b' = x.J.sz * b + n := by rw [hn, ← Nat.mul_add, Nat.add_sub_cancel' hbb]
        rw [hj, add_ofNat_add, toNat_add_ofNat_sub _ (by omega)]
        omega
  refine stepG h hC hA hsB hm hpc h1 h2 (fun q hq ↦ ?_) hbb hbn hg hx hw hal hbd hQ
  rw [hsA.dirty] at hq
  rcases inLim_append.mp (show InLim (A.envAt k g st.data) ([(0, 0, L.F), (0, 0, L.F)] ++ [(r, 0, n)]) q from hq) with hq | hq
  · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (by simp [h3]) hq)
  · obtain ⟨i, hi, rfl⟩ := hinW q hq
    exact .inr (hW i hi).out

/-- **A walk from a cut of the job** with any regions of the claim's, whose facts `P` give the kit's. -/
theorem walkL {tr : MachineState → (MachineState → Prop) → Prop} (hl : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) {code : List Directive}
    (hp : Placed code k) (h : Ok L.F x) (hC : ConOk x L G) (hsA : ShapeL L rxA wsA A) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k x.m0 L.F (x.Out L.F) noH A P g st) (hP : PB x L.N G dT a b Q g st.data)
    (hx : ∀ p ∈ rxA, RdReg x (g p.1) p.2) (hw : Own L.F x wsA g) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf}
    (hrun : run code jt cuts A.i A.S = some lv) (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually tr R st') lv) : Eventually tr R st :=
  At2.walkR (fun s P h ↦ .single (hl s P h)) hp hA ((regs_of hC hP.con hx hw).cutIn h hA.fixed hsA) hrun hret cont

/-- **What a leaf may write**: its frame, and the first of the cut's own regions, `wsA`. -/
theorem lim_ownP {more : List (Nat × Nat)} (h : Ok L.F x) (hsA : ShapeL L rxA (wsA ++ more) A) (hf : Fixed x.m0 L.F g) {q : BitVec 64}
    (hq : InLim (A.envAt k g st.data) ((0, 0, L.F) :: ownLim L rxA wsA) q) :
    scratch x.m0 x.S q ∧ InLim (A.envAt k g st.data) [(0, 0, L.F)] q ∨ ∃ p ∈ wsA, ∃ i < p.2, q = g p.1 + BitVec.ofNat 64 i := by
  rcases inLim_append.mp (show InLim (A.envAt k g st.data) ([(0, 0, L.F)] ++ ownLim L rxA wsA) q from hq) with hq | hq
  · exact .inl ⟨h.limF hsA hf hq, hq⟩
  · obtain ⟨p, hp, bb, sz, hb, e1, e2⟩ := hq
    obtain ⟨⟨p0, i0⟩, hp0, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hi0, hi0', e0⟩ := List.mem_zipIdx hp0
    rcases hsA.regions (g := g) hb with ⟨h0, -⟩ | ⟨-, hro, -⟩ | ⟨i, e, -, -, p', hp', rfl, rfl⟩
    · simp only at h0; omega
    · rw [hsA.ro] at hro; simp at hro; simp only [List.length_append] at hi0; omega
    · simp only at e
      have h2 := (List.getElem?_eq_some_iff.mp hp').2
      have hi1 : i < wsA.length := by omega
      rw [List.getElem_append_left hi1] at h2
      have : p0 = p' := by rw [e0, ← h2]; congr 1; omega
      subst this
      exact .inr ⟨p0, by rw [e0]; exact List.getElem_mem _, addr_of_range (by simpa using e1) (by simpa using e2)⟩

/-- **What a leaf may write**: its frame, and the cut's own regions. -/
theorem lim_own (h : Ok L.F x) (hsA : ShapeL L rxA wsA A) (hf : Fixed x.m0 L.F g) {q : BitVec 64}
    (hq : InLim (A.envAt k g st.data) ((0, 0, L.F) :: ownLim L rxA wsA) q) :
    scratch x.m0 x.S q ∧ InLim (A.envAt k g st.data) [(0, 0, L.F)] q ∨ ∃ p ∈ wsA, ∃ i < p.2, q = g p.1 + BitVec.ofNat 64 i :=
  lim_ownP (more := []) h (by rwa [List.append_nil]) hf hq

/-- **An edge that writes the frame and the first of the cut's own regions, `wsA`**, all of the claim's stack, and makes no element: the other own regions may be elements. -/
theorem stepP {more : List (Nat × Nat)} (h : Ok L.F x) (hC : ConOk x L G) {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k x.m0 L.F (x.Out L.F) noH A P g st)
    (hP : PB x L.N G dT a b Q g st.data) (hsA : ShapeL L rxA (wsA ++ more) A) (hsB : ShapeL L rx ws B) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    (hok : edgeS L rxA wsA σ A B S = true) (hst : ∀ p ∈ wsA, StReg L.F x (g p.1) p.2)
    (hx : ∀ p ∈ rx, RdReg x (gOf σ (A.envAt k g st.data) p.1) p.2) (hw : Own L.F x ws (gOf σ (A.envAt k g st.data)))
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data))) {M : (Nat → BitVec 64) → DataMem → Prop} (hM : M (gOf σ (A.envAt k g st.data)) st'.data.dmem) :
    At2 k x.m0 L.F (x.Out L.F) noH B (fun g d ↦ PB x L.N G dT a b Q' g d ∧ M g d.dmem) (gOf σ (A.envAt k g st.data)) st' := by
  simp only [edgeS, Bool.and_eq_true] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  have hlim := edgeOkF_lim h1
  have hscr : ∀ p ∈ wsA, ∀ i < p.2, scratch x.m0 x.S (g p.1 + BitVec.ofNat 64 i) := fun p hp i hi ↦ by
    have := (hst p hp).2.2 i hi
    exact (h.scr _).2 ⟨this.1, by omega⟩
  have hg : x.J.Grown x.m0 x.S b b st.data.dmem st'.data.dmem :=
    grown_frame _ ((hm.sameOutside_within hA.wf hlim).mono fun q hq ↦ by
      rcases lim_ownP h hsA hA.fixed hq with hq | ⟨p, hp, i, hi, rfl⟩
      · exact hq.1
      · exact hscr p hp i hi) (hm.kept_ro hA.wf)
  refine stepM h hC hA hP hsB hm hpc h1 h2 (fun q hq ↦ ?_) (Nat.le_refl _) hP.bn hg hx hw hal hbd hQ hM
  have cov : ∀ {q}, InLim (A.envAt k g st.data) [(0, 0, L.F)] q → InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty q := fun hq ↦
    covered_all (ex := []) (fun _ _ ↦ rfl) (l := [(0, 0, L.F)]) (by simp [h3]) hq
  rw [hsA.dirty] at hq
  rcases inLim_append.mp hq with hq | hq
  · exact .inl (cov hq)
  · rcases lim_ownP h hsA hA.fixed hq with hq | ⟨p, hp, i, hi, rfl⟩
    · exact .inl (cov hq.2)
    · exact .inr (.inr ((hst p hp).2.2 i hi))

/-- **An edge that writes the frame and the cut's own regions**, all of the claim's stack, and makes no element. -/
theorem stepS (h : Ok L.F x) (hC : ConOk x L G) {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k x.m0 L.F (x.Out L.F) noH A P g st)
    (hP : PB x L.N G dT a b Q g st.data) (hsA : ShapeL L rxA wsA A) (hsB : ShapeL L rx ws B) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    (hok : edgeS L rxA wsA σ A B S = true) (hst : ∀ p ∈ wsA, StReg L.F x (g p.1) p.2)
    (hx : ∀ p ∈ rx, RdReg x (gOf σ (A.envAt k g st.data) p.1) p.2) (hw : Own L.F x ws (gOf σ (A.envAt k g st.data)))
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data))) {M : (Nat → BitVec 64) → DataMem → Prop} (hM : M (gOf σ (A.envAt k g st.data)) st'.data.dmem) :
    At2 k x.m0 L.F (x.Out L.F) noH B (fun g d ↦ PB x L.N G dT a b Q' g d ∧ M g d.dmem) (gOf σ (A.envAt k g st.data)) st' :=
  stepP (more := []) h hC hA hP (by rwa [List.append_nil]) hsB hm hpc hok hst hx hw hal hbd hQ hM

/-- **Bytes that a leaf keeps**: below the frame and in none of the own regions that it may write. -/
theorem unchangedP {more : List (Nat × Nat)} (h : Ok L.F x) {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k x.m0 L.F (x.Out L.F) noH A P g st) (hsA : ShapeL L rxA (wsA ++ more) A)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {σ : List (Nat × Sym)} (hok : edgeS L rxA wsA σ A B S = true) {q : BitVec 64}
    (hq : q.toNat + L.F < (rspOf x.m0).toNat) (hn : ∀ p ∈ wsA, ∀ i < p.2, q ≠ g p.1 + BitVec.ofNat 64 i) : st'.data.dmem.get? q = st.data.dmem.get? q := by
  simp only [edgeS, Bool.and_eq_true] at hok
  refine hm.sameOutside_within hA.wf (edgeOkF_lim hok.1.1) q fun hl ↦ ?_
  rcases lim_ownP h hsA hA.fixed hl with ⟨-, p, hp, bb, sz, hb, e1, -⟩ | ⟨p, hp, i, hi, e⟩
  · rw [List.mem_singleton] at hp
    subst hp
    rcases hsA.regions (g := g) hb with ⟨-, -, -, rfl, -⟩ | ⟨h0, -⟩ | ⟨i, h0, -⟩
    · have := h.fb hA.fixed
      simp only at e1; omega
    · exact h0 rfl
    · simp only at h0; omega
  · exact hn p hp i hi e

/-- **Bytes that a leaf keeps**: below the frame and in none of the cut's own regions. -/
theorem unchanged (h : Ok L.F x) {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k x.m0 L.F (x.Out L.F) noH A P g st) (hsA : ShapeL L rxA wsA A)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {σ : List (Nat × Sym)} (hok : edgeS L rxA wsA σ A B S = true) {q : BitVec 64}
    (hq : q.toNat + L.F < (rspOf x.m0).toNat) (hn : ∀ p ∈ wsA, ∀ i < p.2, q ≠ g p.1 + BitVec.ofNat 64 i) : st'.data.dmem.get? q = st.data.dmem.get? q :=
  unchangedP (more := []) h hA (by rwa [List.append_nil]) hm hok hq hn

/-- The same for a leaf that writes the frame only. -/
theorem unchangedB (h : Ok L.F x) {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k x.m0 L.F (x.Out L.F) noH A P g st) (hsA : ShapeL L rxA wsA A)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {σ : List (Nat × Sym)} (hok : edgeB L σ A B S = true) {q : BitVec 64}
    (hq : q.toNat + L.F < (rspOf x.m0).toNat) : st'.data.dmem.get? q = st.data.dmem.get? q := by
  simp only [edgeB, Bool.and_eq_true] at hok
  refine hm.sameOutside_within hA.wf (edgeOkF_lim hok.1.1) q fun ⟨p, hp, bb, sz, hb, e1, _⟩ ↦ ?_
  rw [List.mem_singleton] at hp
  subst hp
  rcases hsA.regions (g := g) hb with ⟨-, -, -, rfl, -⟩ | ⟨h0, -⟩ | ⟨i, h0, -⟩
  · have := h.fb hA.fixed
    simp only at e1; omega
  · exact h0 rfl
  · simp only at h0; omega

/-- **An edge that writes the frame, the cut's regions `sts` of the claim's stack, and the elements `b` to `b'`**, the bytes of the cut's last region. -/
theorem stepSW (h : Ok L.F x) (hC : ConOk x L G) {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k x.m0 L.F (x.Out L.F) noH A P g st)
    (hP : PB x L.N G dT a b Q g st.data) {sts : List (Nat × Nat)} {j n : Nat} (hsA : ShapeL L rxA (sts ++ [(j, n)]) A)
    (hsB : ShapeL L rx ws B) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    (hok : edgeS L rxA (sts ++ [(j, n)]) σ A B S = true) (hst : ∀ p ∈ sts, StReg L.F x (g p.1) p.2) (hbb : b ≤ b') (hbn : b' ≤ x.J.n)
    (hj : g j = x.J.base + BitVec.ofNat 64 (x.J.sz * b)) (hn : n = x.J.sz * (b' - b)) (hW : ∀ i < n, x.J.W x.c (g j + BitVec.ofNat 64 i))
    (hnew : ∀ i < n, st'.data.dmem.get? (g j + BitVec.ofNat 64 i) = some (x.J.new st.data.dmem (b + i / x.J.sz) (i % x.J.sz)))
    (hx : ∀ p ∈ rx, RdReg x (gOf σ (A.envAt k g st.data) p.1) p.2) (hw : Own L.F x ws (gOf σ (A.envAt k g st.data)))
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data))) {M : (Nat → BitVec 64) → DataMem → Prop} (hM : M (gOf σ (A.envAt k g st.data)) st'.data.dmem) :
    At2 k x.m0 L.F (x.Out L.F) noH B (fun g d ↦ PB x L.N G dT a b' Q' g d ∧ M g d.dmem) (gOf σ (A.envAt k g st.data)) st' := by
  simp only [edgeS, Bool.and_eq_true] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  have hf := h.inv.fits
  have hs := h.ok.size
  have hsn : x.J.sz * b + n ≤ x.J.sz * x.J.n := by
    rw [hn, ← Nat.mul_add, Nat.add_sub_cancel' hbb]; exact Nat.mul_le_mul_left _ hbn
  have hso := hm.sameOutside_within hA.wf (edgeOkF_lim h1)
  have hg : x.J.Grown x.m0 x.S b b' st.data.dmem st'.data.dmem := by
    refine ⟨fun e h1 h2 i hi ↦ ?_, fun q hq hq' ↦ hso q fun hl ↦ ?_, hm.kept_ro hA.wf⟩
    · have hlt : x.J.sz * (e - b) + i < n := by
        have : x.J.sz * (e - b) + x.J.sz ≤ n := by rw [hn, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      have := hnew _ hlt
      rw [hj, add_ofNat_add, ← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' h1, Nat.mul_add_div hs, Nat.div_eq_of_lt hi, Nat.add_zero,
        Nat.add_sub_cancel' h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hi] at this
      exact this
    · rcases lim_own h hsA hA.fixed hl with hl | ⟨p, hp, i, hi, rfl⟩
      · exact hq hl.1
      · rcases List.mem_append.mp hp with hp | hp
        · have := (hst p hp).2.2 i hi
          exact hq ((h.scr _).2 ⟨this.1, by omega⟩)
        · obtain rfl := List.mem_singleton.mp hp
          apply hq'
          have hi : i < n := hi
          have hm' : x.J.sz * b' = x.J.sz * b + n := by rw [hn, ← Nat.mul_add, Nat.add_sub_cancel' hbb]
          simp only [hj]
          rw [add_ofNat_add, toNat_add_ofNat_sub _ (by omega)]
          omega
  refine stepM h hC hA hP hsB hm hpc h1 h2 (fun q hq ↦ ?_) hbb hbn hg hx hw hal hbd hQ hM
  have cov : ∀ {q}, InLim (A.envAt k g st.data) [(0, 0, L.F)] q → InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty q := fun hq ↦
    covered_all (ex := []) (fun _ _ ↦ rfl) (l := [(0, 0, L.F)]) (by simp [h3]) hq
  rw [hsA.dirty] at hq
  rcases inLim_append.mp hq with hq | hq
  · exact .inl (cov hq)
  · rcases lim_own h hsA hA.fixed hq with hq | ⟨p, hp, i, hi, rfl⟩
    · exact .inl (cov hq.2)
    · rcases List.mem_append.mp hp with hp | hp
      · exact .inr (.inr ((hst p hp).2.2 i hi))
      · obtain rfl := List.mem_singleton.mp hp
        exact .inr (.inl (hW i hi).out)

/-- **A walk from a cut of the job**, under any step relation that takes the claim's confined steps. -/
theorem walk {tr : MachineState → (MachineState → Prop) → Prop} (hl : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) {code : List Directive}
    (hp : Placed code k) (h : Ok L.F x) (hC : ConOk x L G) (hsA : Shape L rxA wA A)
    (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G dT a b Q) g st)
    (hx : ∀ p ∈ rxA, RdReg x (g p.1) p.2) (hw : ∀ p ∈ wA, WrReg x (g p.1) p.2) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf}
    (hrun : run code jt cuts A.i A.S = some lv) (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually tr R st') lv) : Eventually tr R st :=
  At2.walkR (fun s P h ↦ .single (hl s P h)) hp hA ((regs_of hC hA.p.con hx (.of_opt hw)).cutIn h hA.fixed hsA) hrun hret cont

/-- The same state with the elements counted from here. -/
theorem rebase (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G dT a b Q) g st) (e : Nat) (he : e ≤ x.J.n) :
    At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G st.data.dmem e e Q) g st :=
  { hA with p := ⟨hA.p.df, hA.p.con, Nat.le_refl _, he, hA.p.inv, hA.p.inv, ChunkJob.Grown.refl _ _ _ _ _, hA.p.q⟩ }

/-- **The facts of a cut replaced** by what follows from them. -/
theorem weaken (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G dT a b Q) g st) (hq : Q g → Q' g) :
    At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G dT a b Q') g st :=
  { hA with p := { hA.p with q := hq hA.p.q } }

/-! ## The entry and the return -/

end

@[expose] public section

/-- The entry's registers, each its ghost, RSP at the end of the frame. -/
def entryRegs (F : Nat) : List (Reg64 × Sym) := allRegs.map fun r ↦ (r, if r == .rsp then .ptr 0 F else .var r.idx)

/-- **The cut at the trampoline's entry.** -/
def Lay.entry (L : Lay) (al : List (Sym × Nat × Int)) (bd : List (Sym × Nat)) : Cut2 :=
  L.cut 0 [] none (entryRegs L.F) [] [⟨0, L.F, 8, .var 16⟩] al bd

/-- The ghosts at the entry: the machine's, then the job's words. -/
def g0 (x : Ctx) (F : Nat) (G : Nat → BitVec 64) (j : Nat) : BitVec 64 := if j < 18 then fixedG x.m0 F j else G j

/-- **The check of the return**: the caller's registers and RSP, and no write. -/
def leaveOk (L : Lay) (A : Cut2) (S : SState) (a : Sym) : Bool := exitOk L.F A.toCut S a []

end

public section

variable [Host] {x : Ctx} {L : Lay} {k : Nat} {A : Cut2} {G : Nat → BitVec 64} {dT : DataMem} {a b : Nat} {Q : (Nat → BitVec 64) → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

omit [Host] in
theorem g0_fixed (x : Ctx) (F : Nat) (G : Nat → BitVec 64) : Fixed x.m0 F (g0 x F G) := by
  have e : ∀ j < 18, g0 x F G j = fixedG x.m0 F j := fun j hj ↦ ite_eq_left hj
  refine ⟨fun r ↦ (e r.idx (by cases r <;> decide)).trans (fixedG_reg _ _ r), e 16 (by decide), ?_⟩
  rw [e 17 (by decide)]
  exact BitVec.sub_add_cancel _ _

/-- **The trampoline's entry is at the entry's cut**, where memory holds the job's words (`hW`). -/
theorem enter (h : Ok L.F x) (hC : ConOk x L G) {al : List (Sym × Nat × Int)} {bd : List (Sym × Nat)} (e : Nat) (he : e ≤ x.J.n)
    (hW : ∀ w ∈ L.words, ∀ i < w.n, x.m0.dmem.get? (((L.entry al bd).envAt k (g0 x L.F G) x.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval ((L.entry al bd).envAt k (g0 x L.F G) x.m0)) i))
    (hlab : ∀ p ∈ L.labs, ((L.entry al bd).envAt k (g0 x L.F G) x.m0).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ al, p.1.eval ((L.entry al bd).envAt k (g0 x L.F G) x.m0) =
      ((L.entry al bd).envAt k (g0 x L.F G) x.m0).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hbd : ∀ p ∈ bd, (p.1.eval ((L.entry al bd).envAt k (g0 x L.F G) x.m0)).toNat < p.2) :
    At2 k x.m0 L.F (x.Out L.F) noH (L.entry al bd) (PB x L.N G x.m0.dmem e e fun _ ↦ True) (g0 x L.F G) ⟨x.m0, Host.addrOf k⟩ := by
  have hsh : Shape L [] none (L.entry al bd) := Lay.cut_shape ..
  have hf := g0_fixed x L.F G
  have hc : ∀ j, 18 ≤ j → j < L.N → g0 x L.F G j = G j := fun j h1 _ ↦ ite_eq_right (by omega)
  have hr : Regs x L [] [] (g0 x L.F G) := regs_of hC hc (by simp) ⟨by simp, by simp⟩
  have hfr := hr.fresh h hf hsh (d := x.m0) h.inv (Kept.refl _)
  have hrsp := h.rsp
  have hroom := h.room
  have hfb := h.fb hf
  have hmapF : ∀ i < L.F + 8, (x.m0.dmem.get? (g0 x L.F G 17 + BitVec.ofNat 64 i)).isSome := fun i hi ↦ by
    have h1 := (h.scrR _).1 (h.frameB hf hi).1
    obtain ⟨o, ho, e⟩ := addr_of_range (b := rspOf x.m0 - BitVec.ofNat 64 x.S) (n := x.S + 8) (a := g0 x L.F G 17 + BitVec.ofNat 64 i)
      (by rw [toNat_sub hrsp.1]; exact h1.1) (by rw [toNat_sub hrsp.1]; omega)
    rw [e]; exact h.stk.2.2 o ho
  have frame : ∀ {r bb n}, ((L.entry al bd).regions (g0 x L.F G))[r]? = some (bb, n) → r < 1 → bb = g0 x L.F G 17 ∧ n = L.F + 8 ∧ r = 0 :=
    fun {r bb n} hb hr ↦ by
      rcases hsh.regions hb with ⟨h0, -, -, h1, h2⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
      · exact ⟨h1, h2, h0⟩
      · omega
      · omega
  have hwf : ((L.entry al bd).envAt k (g0 x L.F G) x.m0).WFRo := by
    refine ⟨fun r bb n hb ↦ ?_, fun r bb n hb i hi ↦ ?_, fun r r' bb bb' n n' hro hne hb hb' ↦ ?_⟩
    · by_cases hr : r < 1
      · obtain ⟨rfl, rfl, -⟩ := frame hb hr; omega
      · exact (hfr r (by omega) bb n hb).2.1
    · by_cases hr : r < 1
      · obtain ⟨rfl, rfl, -⟩ := frame hb hr; exact hmapF i hi
      · exact (hfr r (by omega) bb n hb).1 i hi
    · by_cases hr : r < 1
      · obtain ⟨-, -, rfl⟩ := frame hb hr
        have := (hfr r' (by omega) bb' n' hb').2.2.1 0 bb n (Ne.symm (Ne.symm hne)) hb (.inr hro)
        unfold Apart at this; omega
      · have := (hfr r (by omega) bb n hb).2.2.1 r' bb' n' (Ne.symm hne) hb' (.inl hro)
        unfold Apart at this; omega
  have hb0 : ((L.entry al bd).envAt k (g0 x L.F G) x.m0).regions[0]? = some (g0 x L.F G 17, L.F + 8) := rfl
  refine ⟨rfl, hf, hwf, Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) hlab hal (fun p hp ↦ (by cases hp)) hbd, Kept.refl _,
    SameOutside.refl _ _, fun r bb n hb hbo i hi ho ↦ ?_, fun r hr ↦ (by cases hr),
    ⟨h.rule.df, hc, Nat.le_refl _, he, h.inv, h.inv, ChunkJob.Grown.refl _ _ _ _ _, trivial⟩⟩
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    by_cases hr : r = .rsp
    · subst hr
      exact hf.base.symm.trans (eval_ptr hb0 L.F).symm
    · simp only [show (r == Reg64.rsp) = false by cases r <;> first | rfl | exact absurd rfl hr, Bool.false_eq_true, ite_false]
      exact (hf.regs r).symm
  · have hw : w ∈ (⟨0, L.F, 8, .var 16⟩ : Write) :: L.words := hw
    rcases List.mem_cons.mp hw with rfl | hw
    · show x.m0.dmem.get? (((L.entry al bd).envAt k (g0 x L.F G) x.m0).base 0 + BitVec.ofNat 64 (L.F + i)) = some (byteOf (g0 x L.F G 16) i)
      rw [Env.base_eq hb0, BitVec.ofNat_add, ← BitVec.add_assoc, hf.base, hf.ret]
      refine get?_of_word (fun j hj ↦ ?_) hi
      have := hmapF (L.F + j) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, hf.base] at this
    · exact hW w hw i hi
  · by_cases hr : r < 1
    · obtain ⟨rfl, rfl, -⟩ := frame hb hr
      have h1 := h.frameB hf hi
      rcases ho with ho | ⟨-, ho⟩
      · exact h.off _ h1.1 (.inr ho)
      · rw [h1.2] at ho; omega
    · exact (hfr r (by omega) bb n hb).2.2.2.1 hbo i hi ho

/-- **The return**: the caller's registers, and memory as at the last cut. -/
theorem leave (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G dT a b Q) g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt k g st.data))) (hok : leaveOk L A S a = true) :
    st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧ (∀ r, calleeSaved r = true → st'.data.regs.get64 r = x.m0.regs.get64 r) ∧
      st'.data.df = false ∧ st'.data.dmem = st.data.dmem := by
  obtain ⟨e1, e2, e3⟩ := hA.fixed.exit hm hpc hok
  have hw : writesWithin S [] = true := by
    have := hok
    simp only [leaveOk, exitOk, Bool.and_eq_true] at this
    exact this.2
  refine ⟨e1, e2, e3, hm.df.trans hA.p.df, Std.ExtHashMap.ext_getElem? fun q ↦ ?_⟩
  rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
  exact hm.sameOutside_within hA.wf hw q fun ⟨_, h, _⟩ ↦ by cases h

end

end ProverX64V3Clmul.Whir.ChunkWalk
