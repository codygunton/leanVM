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

/-- **What all cuts of a job's code have**: the frame's size, the read-only regions (a ghost for the base, and the size), the labels at regions' bases,
the words known in them, and `N`: the ghosts `18` to `N` stand for the job's own words. -/
structure Lay where
  F : Nat
  ro : List (Nat × Nat)
  labs : List (Label × Nat) := []
  words : List Write
  N : Nat

/-- A cut at directive `i`, with the read-only regions `rx` besides `L.ro`, and the region `w` of the claim's chunks, if any. -/
def Lay.cut (L : Lay) (i : Nat) (rx : List (Nat × Nat)) (w : Option (Nat × Nat)) (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym))
    (words : List Write) (aliases : List (Sym × Nat × Int) := []) (bounds : List (Sym × Nat) := []) : Cut2 where
  i := i
  rs := (17, L.F + 8) :: (L.ro ++ rx ++ w.toList)
  regs := regs
  vregs := vregs
  words := words ++ L.words
  bounds := bounds
  aliases := aliases
  ro := List.range' 1 (L.ro ++ rx).length
  dirty := [(0, 0, L.F)]
  born := if w.isSome then [(L.ro ++ rx).length + 1] else []
  labels := L.labs

/-- The shape of `Lay.cut`. -/
structure Shape (L : Lay) (rx : List (Nat × Nat)) (w : Option (Nat × Nat)) (B : Cut2) : Prop where
  rs : B.rs = (17, L.F + 8) :: (L.ro ++ rx ++ w.toList)
  ro : B.ro = List.range' 1 (L.ro ++ rx).length
  dirty : B.dirty = [(0, 0, L.F)]
  born : B.born = if w.isSome then [(L.ro ++ rx).length + 1] else []

/-- `n` bytes from `b` that the claim reads. -/
def RdReg (x : Ctx) (b : BitVec 64) (n : Nat) : Prop := NoWrap b n ∧ 0 < n ∧ ∀ i < n, x.J.Reads (b + BitVec.ofNat 64 i)

/-- `n` bytes from `b` of the claim's chunks. -/
def WrReg (x : Ctx) (b : BitVec 64) (n : Nat) : Prop := NoWrap b n ∧ 0 < n ∧ ∀ i < n, x.J.W x.c (b + BitVec.ofNat 64 i)

/-- **The regions of a cut are bytes that the claim may use.** -/
structure Regs (x : Ctx) (L : Lay) (rx : List (Nat × Nat)) (w : Option (Nat × Nat)) (g : Nat → BitVec 64) : Prop where
  ro : ∀ p ∈ L.ro ++ rx, RdReg x (g p.1) p.2
  w : ∀ p ∈ w, WrReg x (g p.1) p.2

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

variable {rx : List (Nat × Nat)} {w : Option (Nat × Nat)} {B : Cut2} {g : Nat → BitVec 64}

theorem Lay.cut_shape (L : Lay) (i : Nat) (rx : List (Nat × Nat)) (w : Option (Nat × Nat)) (regs : List (Reg64 × Sym))
    (vregs : List (RegMm × List Sym)) (words : List Write) (al : List (Sym × Nat × Int)) (bd : List (Sym × Nat)) :
    Shape L rx w (L.cut i rx w regs vregs words al bd) := ⟨rfl, rfl, rfl, rfl⟩

/-- **A region of a cut** is the frame, bytes that are read, or the region of the claim's chunks. -/
theorem Shape.regions (hs : Shape L rx w B) {r : Nat} {b : BitVec 64} {n : Nat} (hb : (B.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ r ∉ B.ro ∧ r ∉ B.born ∧ b = g 17 ∧ n = L.F + 8) ∨
      (r ≠ 0 ∧ r ∈ B.ro ∧ r ∉ B.born ∧ ∃ p ∈ L.ro ++ rx, b = g p.1 ∧ n = p.2) ∨
      (r = (L.ro ++ rx).length + 1 ∧ r ∉ B.ro ∧ r ∈ B.born ∧ ∃ p ∈ w, b = g p.1 ∧ n = p.2) := by
  rw [Cut.regions_get, hs.rs] at hb
  obtain ⟨⟨j, n'⟩, hq, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [hs.ro, hs.born]
  generalize hl : L.ro ++ rx = l at hq ⊢
  have hbw : ∀ r, r ≤ l.length → r ∉ (if w.isSome then [l.length + 1] else []) := fun r hr hm ↦ by
    split at hm
    · rw [List.mem_singleton] at hm; omega
    · cases hm
  cases r with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact .inl ⟨rfl, by simp, hbw 0 (Nat.zero_le _), rfl, rfl⟩
  | succ r =>
    rw [List.getElem?_cons_succ] at hq
    by_cases hr : r < l.length
    · rw [List.getElem?_append_left hr] at hq
      exact .inr (.inl ⟨by omega, by simp; omega, hbw _ hr, (j, n'), List.mem_of_getElem? hq, rfl, rfl⟩)
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hr)] at hq
      cases w with
      | none => simp at hq
      | some p =>
        have h0 : r - l.length = 0 := by
          have := (List.getElem?_eq_some_iff.mp hq).1
          simp at this; omega
        rw [h0] at hq
        simp only [Option.toList_some, List.getElem?_cons_zero, Option.some.injEq] at hq
        subst hq
        have e : r + 1 = l.length + 1 := by omega
        exact .inr (.inr ⟨e, by simp; omega, by simp [e], (j, n'), rfl, rfl, rfl⟩)

/-- **A cut's regions are within what the claim may read and write.** -/
theorem Regs.cutIn (h : Ok L.F x) (hf : Fixed x.m0 L.F g) (hs : Shape L rx w B) (hr : Regs x L rx w g) : B.In x.Rd x.Wr g := by
  intro r b n hb i hi
  rcases hs.regions hb with ⟨-, -, -, rfl, rfl⟩ | ⟨-, hro, -, p, hp, rfl, rfl⟩ | ⟨-, -, -, p, hp, rfl, rfl⟩
  · have := (h.frameB hf hi).1
    exact ⟨.inr (.inr this), fun _ ↦ .inr this⟩
  · exact ⟨.inl ((hr.ro p hp).2.2 i hi), fun hn ↦ absurd hro hn⟩
  · have := (hr.w p hp).2.2 i hi
    exact ⟨.inr (.inl this), fun _ ↦ .inl this⟩

/-- **The regions of a cut are new ones**, all but the frame: mapped, not wrapping around, the frame and the claim's region apart from the others. -/
theorem Regs.fresh (h : Ok L.F x) (hf : Fixed x.m0 L.F g) (hs : Shape L rx w B) (hr : Regs x L rx w g) {d : MachineData}
    (hi : x.J.ChunkInv d.dmem) : Fresh2 x.m0 d (x.Out L.F) B g 1 := by
  have hfr : ∀ p ∈ L.ro ++ rx, ∀ i < L.F + 8, ∀ j < p.2, g 17 + BitVec.ofNat 64 i ≠ g p.1 + BitVec.ofNat 64 j := fun p hp i hi j hj e ↦
    h.off _ (h.frameB hf hi).1 (.inl (e ▸ (hr.ro p hp).2.2 j hj))
  have hfw : ∀ p ∈ w, ∀ i < L.F + 8, ∀ j < p.2, g 17 + BitVec.ofNat 64 i ≠ g p.1 + BitVec.ofNat 64 j := fun p hp i hi j hj e ↦
    h.off _ (h.frameB hf hi).1 (.inr (e ▸ ((hr.w p hp).2.2 j hj).out))
  have hrw : ∀ p ∈ L.ro ++ rx, ∀ p' ∈ w, ∀ i < p.2, ∀ j < p'.2, g p.1 + BitVec.ofNat 64 i ≠ g p'.1 + BitVec.ofNat 64 j :=
    fun p hp p' hp' i hi' j hj e ↦ hi.apart _ ((hr.w p' hp').2.2 j hj).out (e ▸ (hr.ro p hp).2.2 i hi')
  intro r hr1 b n hb
  rcases hs.regions hb with ⟨h0, -⟩ | ⟨-, hro, hbo, p, hp, rfl, rfl⟩ | ⟨er, hro, hbo, p, hp, rfl, rfl⟩
  · omega
  · obtain ⟨hw, hn, hR⟩ := hr.ro p hp
    refine ⟨fun i hi' ↦ h.mapped _ hi _ (hR i hi'), hw, fun r2 b2 n2 hne hb2 hor ↦ ?_, fun _ i hi' ho ↦ ?_, fun hm ↦ absurd hm hbo⟩
    · rcases hs.regions hb2 with ⟨-, -, -, rfl, rfl⟩ | ⟨-, hro2, -⟩ | ⟨-, -, -, p', hp', rfl, rfl⟩
      · exact apart_of hn (by omega) fun i hi1 j hj ↦ (hfr p hp j hj i hi1).symm
      · exact absurd hor (by simp [hro, hro2])
      · exact apart_of hn (hr.w p' hp').2.1 (hrw p hp p' hp')
    · rcases ho with ho | ⟨h1, h2⟩
      · exact hi.apart _ ho (hR i hi')
      · exact h.off _ ((h.scrR _).2 ⟨h1, by omega⟩) (.inl (hR i hi'))
  · obtain ⟨hw, hn, hW⟩ := hr.w p hp
    refine ⟨fun i hi' ↦ ?_, hw, fun r2 b2 n2 hne hb2 hor ↦ ?_, fun hm ↦ absurd hbo hm, fun _ i hi' ↦ .inl (.inl (hW i hi').out)⟩
    · have := hi.mapped _ (hW i hi').out
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    · rcases hs.regions hb2 with ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, -, p', hp', rfl, rfl⟩ | ⟨e2, -⟩
      · exact apart_of hn (by omega) fun i hi1 j hj ↦ (hfw p hp j hj i hi1).symm
      · exact apart_of hn (hr.ro p' hp').2.1 fun i hi1 j hj ↦ (hrw p' hp' p hp j hj i hi1).symm
      · exact absurd (e2.trans er.symm) hne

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

section
variable {J : ChunkJob} {m : MachineData} {S a b : Nat} {d d' : DataMem}

/-- Writes to the claim's stack make no element. -/
theorem grown_frame (a : Nat) (hs : SameOutside d d' (scratch m S)) (hk : Kept d d') : J.Grown m S a a d d' :=
  ⟨fun _ h h' ↦ absurd h' (by omega), fun p hp _ ↦ hs p hp, hk⟩

end

variable [Host] {x : Ctx} {L : Lay} {k : Nat} {A B : Cut2} {rxA rx : List (Nat × Nat)} {wA w : Option (Nat × Nat)} {G : Nat → BitVec 64}
  {dT : DataMem} {a b b' : Nat} {Q Q' : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

omit [Host] in
/-- **The regions of a cut**, from those of every cut and its own. -/
theorem regs_of (hC : ConOk x L G) (hc : ∀ j, 18 ≤ j → j < L.N → g j = G j) (hx : ∀ p ∈ rx, RdReg x (g p.1) p.2)
    (hw : ∀ p ∈ w, WrReg x (g p.1) p.2) : Regs x L rx w g :=
  ⟨fun p hp ↦ (List.mem_append.mp hp).elim (fun hp ↦ by obtain ⟨h1, h2, h3⟩ := hC p hp; rw [hc _ h1 h2]; exact h3) (hx p), hw⟩

/-- The bytes of the frame are the claim's stack. -/
theorem Ok.limF (h : Ok L.F x) (hA : Shape L rxA wA A) (hf : Fixed x.m0 L.F g) {q : BitVec 64} (hq : InLim (A.envAt k g st.data) [(0, 0, L.F)] q) :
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
    At2 k x.m0 L.F (x.Out L.F) noH B (PB x L.N G dT a b' Q') (gOf σ (A.envAt k g st.data)) st' := by
  have hP := hA.p
  have hc : ∀ j, 18 ≤ j → j < L.N → gOf σ (A.envAt k g st.data) j = G j := fun j h1 h2 ↦ (gOf_low hσ _ h2).trans (hP.con j h1 h2)
  have hi : x.J.ChunkInv st'.data.dmem := hg.inv h.ok hP.inv h.off hbn
  have h18 : σ.all (fun q ↦ Nat.ble 18 q.1) = true := by
    unfold edgeOkF at hok
    simp only [Bool.and_eq_true] at hok
    exact hok.1.1.1.1.1.1.1.1.2
  have hf : Fixed x.m0 L.F (gOf σ (A.envAt k g st.data)) := hA.fixed.of_low fun j hj ↦ gOf_low h18 _ hj
  refine hA.nextFO hm hpc hok ((regs_of hC hc hx hw).fresh h hf hsB hi) hal hbd (fun q hq ↦ ?_)
    ⟨hm.df.trans hP.df, hc, Nat.le_trans hP.ab hbb, hbn, hP.inv0, hi, hP.grown.trans h.ok hP.inv0 h.off hg hP.ab hbb hbn, hQ⟩
  rcases hq with hq | hq
  · exact (hcov q hq).imp_right fun h ↦ .inr (.inl (.inl h))
  · exact hq.elim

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

/-- **A walk from a cut of the job**, under any step relation that takes the claim's confined steps. -/
theorem walk {tr : MachineState → (MachineState → Prop) → Prop} (hl : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) {code : List Directive}
    (hp : Placed code k) (h : Ok L.F x) (hC : ConOk x L G) (hsA : Shape L rxA wA A)
    (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G dT a b Q) g st)
    (hx : ∀ p ∈ rxA, RdReg x (g p.1) p.2) (hw : ∀ p ∈ wA, WrReg x (g p.1) p.2) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf}
    (hrun : run code jt cuts A.i A.S = some lv) (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually tr R st') lv) : Eventually tr R st :=
  At2.walkR hl hp hA ((regs_of hC hA.p.con hx hw).cutIn h hA.fixed hsA) hrun hret cont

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
  have hr : Regs x L [] none (g0 x L.F G) := regs_of hC hc (by simp) (by simp)
  have hfr := hr.fresh h hf hsh (d := x.m0) h.inv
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
