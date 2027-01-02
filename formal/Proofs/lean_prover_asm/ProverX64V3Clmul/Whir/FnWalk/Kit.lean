module

public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds

/-!
# A function on bytes that it only reads and bytes of its caller that it writes: what the walks of its code share

As `ChunkWalk.Kit`, without a chunk job. The walk goes through cuts of one shape: region `0` is the frame with the return address, then come regions that the
function only reads, then regions of its own bytes, which it writes, each apart from the others.

- `Fx`, `Ok`: a call, its bytes `Fix` and `Own`, and what it finds at its entry. `Lay`: what all cuts have. `cut`: a cut.
- `PB`: the facts of every cut: the bytes off `Own` and the stack are as at the entry, and `P`, what the cut says of its ghosts and of memory.
- `step`: an edge that writes its frame and the ranges `own` of its own regions: what memory is after it is the caller's to say, from the walk's state.
- `walkAt`: a walk whose leaves pass a check. `enter`, `leave`: the entry and the return.
-/

namespace ProverX64V3Clmul.Whir.FnWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.ChunkWalk (toNat_sub toNat_off apart_of lookup_none gOf_low noH allOf_of leafAt leafAt_spec)

@[expose] public section

/-- A call entered at `m0` with `S` bytes of stack, the bytes that it only reads, and those that it may also write. -/
structure Fx where
  m0 : MachineData
  S : Nat
  Fix : BitVec 64 → Prop
  Own : BitVec 64 → Prop

namespace Fx
variable (x : Fx)

def Rd (q : BitVec 64) : Prop := x.Fix q ∨ x.Own q ∨ scratchRet x.m0 x.S q
def Wr (q : BitVec 64) : Prop := x.Own q ∨ scratchRet x.m0 x.S q

/-- The outer memory of the cuts: the function's own bytes, and the stack below the frame of `F` bytes. -/
def Out (F : Nat) (q : BitVec 64) : Prop := x.Own q ∨ ((rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat + F < (rspOf x.m0).toNat)

end Fx

/-- **What the call finds**, with a frame of `F` bytes. -/
structure Ok (F : Nat) (x : Fx) : Prop where
  stk : StackOk x.m0 x.S
  room : F ≤ x.S
  df : x.m0.df = false
  off : ∀ q, scratchRet x.m0 x.S q → ¬ x.Fix q ∧ ¬ x.Own q
  apart : ∀ q, x.Fix q → ¬ x.Own q
  fixMap : ∀ q, x.Fix q → (x.m0.dmem.get? q).isSome
  ownMap : ∀ q, x.Own q → (x.m0.dmem.get? q).isSome

/-- **What all cuts have**: the frame's size, the read-only regions (a ghost for the base, and the size), the labels, the words known in them, and `N`: the
ghosts `18` to `N` are the call's constants. -/
structure Lay where
  F : Nat
  ro : List (Nat × Nat)
  labs : List (Label × Nat) := []
  words : List Write
  N : Nat

/-- A cut at directive `i`, with the read-only regions `rx` besides `L.ro`, and the own regions `own`. -/
def Lay.cut (L : Lay) (i : Nat) (rx own : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym)) (words : List Write)
    (aliases : List (Sym × Nat × Int) := []) (bounds : List (Sym × Nat) := []) : Cut2 where
  i := i
  rs := (17, L.F + 8) :: (L.ro ++ rx ++ own)
  regs := regs
  vregs := vregs
  words := words ++ L.words
  bounds := bounds
  aliases := aliases
  ro := List.range' 1 (L.ro ++ rx).length
  dirty := [(0, 0, L.F)]
  born := List.range' ((L.ro ++ rx).length + 1) own.length
  labels := L.labs

/-- The shape of `Lay.cut`. -/
structure Shape (L : Lay) (rx own : List (Nat × Nat)) (B : Cut2) : Prop where
  rs : B.rs = (17, L.F + 8) :: (L.ro ++ rx ++ own)
  ro : B.ro = List.range' 1 (L.ro ++ rx).length
  dirty : B.dirty = [(0, 0, L.F)]
  born : B.born = List.range' ((L.ro ++ rx).length + 1) own.length

/-- `n` bytes from `b` of the bytes `X`. -/
def Reg (X : BitVec 64 → Prop) (b : BitVec 64) (n : Nat) : Prop := NoWrap b n ∧ 0 < n ∧ ∀ i < n, X (b + BitVec.ofNat 64 i)

/-- The own regions: the function's own bytes, each region apart from the others. -/
structure OwnOk (x : Fx) (own : List (Nat × Nat)) (g : Nat → BitVec 64) : Prop where
  reg : ∀ p ∈ own, Reg x.Own (g p.1) p.2
  apart : own.Pairwise fun p p' ↦ Apart (g p.1) p.2 (g p'.1) p'.2

/-- The constants `G`: the bases of the regions of every cut are bytes that the function reads. -/
def ConOk (x : Fx) (L : Lay) (G : Nat → BitVec 64) : Prop := ∀ p ∈ L.ro, 18 ≤ p.1 ∧ p.1 < L.N ∧ Reg x.Fix (G p.1) p.2

/-- **The facts of every cut.** -/
structure PB (x : Fx) (N : Nat) (G : Nat → BitVec 64) (P : (Nat → BitVec 64) → DataMem → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  con : ∀ j, 18 ≤ j → j < N → g j = G j
  fix : ∀ q, x.Fix q → d.dmem.get? q = x.m0.dmem.get? q
  map : ∀ q, x.Own q → (d.dmem.get? q).isSome
  off : ∀ q, ¬ x.Own q → ¬ scratchRet x.m0 x.S q → d.dmem.get? q = x.m0.dmem.get? q
  p : P g d.dmem

/-- **The check of an edge** that writes the frame and the ranges `own`, and sets ghosts from `L.N` on. -/
def edge (L : Lay) (σ : List (Nat × Sym)) (A B : Cut2) (S : SState) (own : List (Nat × Nat × Nat) := []) : Bool :=
  edgeOkF 18 σ A B 1 S ((0, 0, L.F) :: own) && σ.all (fun q ↦ Nat.ble L.N q.1) && covered σ [] A B (0, 0, L.F) && own.all fun r ↦ A.born.contains r.1

end

public section

variable {F : Nat} {x : Fx} {L : Lay}

theorem Ok.rsp (h : Ok F x) : x.S ≤ (rspOf x.m0).toNat ∧ (rspOf x.m0).toNat + 8 ≤ 2 ^ 64 := ⟨h.stk.1, h.stk.2.1⟩

theorem Ok.scr (h : Ok F x) (q : BitVec 64) : scratch x.m0 x.S q ↔ (rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (rspOf x.m0).toNat := by
  have h1 := h.rsp
  unfold scratch
  rw [inRange_iff (by rw [toNat_sub h1.1]; omega), toNat_sub h1.1]
  omega

theorem Ok.scrR (h : Ok F x) (q : BitVec 64) : scratchRet x.m0 x.S q ↔ (rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (rspOf x.m0).toNat + 8 := by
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

/-- A frame byte is one of the call's stack. -/
theorem Ok.frameB (h : Ok F x) {g : Nat → BitVec 64} (hf : Fixed x.m0 F g) {i : Nat} (hi : i < F + 8) :
    scratchRet x.m0 x.S (g 17 + BitVec.ofNat 64 i) ∧ (g 17 + BitVec.ofNat 64 i).toNat = (g 17).toNat + i := by
  have hb := h.fb hf
  have hr := h.room
  have h1 := h.rsp
  have e := toNat_off (a := g 17) (n := F + 8) (by unfold NoWrap; omega) hi
  exact ⟨(h.scrR _).2 (by rw [e]; omega), e⟩

/-! ## The regions of a cut -/

variable {rx own : List (Nat × Nat)} {B : Cut2} {g : Nat → BitVec 64}

theorem Lay.cut_shape (L : Lay) (i : Nat) (rx own : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym)) (words : List Write)
    (al : List (Sym × Nat × Int)) (bd : List (Sym × Nat)) : Shape L rx own (L.cut i rx own regs vregs words al bd) := ⟨rfl, rfl, rfl, rfl⟩

/-- **A region of a cut** is the frame, bytes that are read, or an own region. -/
theorem Shape.regions (hs : Shape L rx own B) {r : Nat} {b : BitVec 64} {n : Nat} (hb : (B.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ r ∉ B.ro ∧ r ∉ B.born ∧ b = g 17 ∧ n = L.F + 8) ∨
      (r ≠ 0 ∧ r ∈ B.ro ∧ r ∉ B.born ∧ ∃ p ∈ L.ro ++ rx, b = g p.1 ∧ n = p.2) ∨
      (∃ i p, r = (L.ro ++ rx).length + 1 + i ∧ r ∉ B.ro ∧ r ∈ B.born ∧ own[i]? = some p ∧ b = g p.1 ∧ n = p.2) := by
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
      have := (List.getElem?_eq_some_iff.mp hq).1
      exact .inr (.inr ⟨r - l.length, (j, n'), by omega, by simp; omega, by simp; omega, hq, rfl, rfl⟩)

/-- An own region of a cut. -/
theorem Shape.own_get (hs : Shape L rx own B) {i : Nat} {p : Nat × Nat} (h : own[i]? = some p) (g : Nat → BitVec 64) :
    (B.regions g)[(L.ro ++ rx).length + 1 + i]? = some (g p.1, p.2) := by
  rw [Cut.regions_get, hs.rs, show (L.ro ++ rx).length + 1 + i = ((L.ro ++ rx).length + i) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, h]
  rfl

/-- **The regions of a cut are bytes that the function may use.** -/
structure Regs (x : Fx) (L : Lay) (rx own : List (Nat × Nat)) (g : Nat → BitVec 64) : Prop where
  ro : ∀ p ∈ L.ro ++ rx, Reg x.Fix (g p.1) p.2
  own : OwnOk x own g

theorem regs_of {G : Nat → BitVec 64} (hC : ConOk x L G) (hc : ∀ j, 18 ≤ j → j < L.N → g j = G j) (hx : ∀ p ∈ rx, Reg x.Fix (g p.1) p.2)
    (hw : OwnOk x own g) : Regs x L rx own g :=
  ⟨fun p hp ↦ (List.mem_append.mp hp).elim (fun hp ↦ by obtain ⟨h1, h2, h3⟩ := hC p hp; rw [hc _ h1 h2]; exact h3) (hx p), hw⟩

theorem Regs.cutIn (h : Ok L.F x) (hf : Fixed x.m0 L.F g) (hs : Shape L rx own B) (hr : Regs x L rx own g) : B.In x.Rd x.Wr g := by
  intro r b n hb i hi
  rcases hs.regions hb with ⟨-, -, -, rfl, rfl⟩ | ⟨-, hro, -, p, hp, rfl, rfl⟩ | ⟨j, p, -, -, -, hp, rfl, rfl⟩
  · have := (h.frameB hf hi).1
    exact ⟨.inr (.inr this), fun _ ↦ .inr this⟩
  · exact ⟨.inl ((hr.ro p hp).2.2 i hi), fun hn ↦ absurd hro hn⟩
  · have := (hr.own.reg p (List.mem_of_getElem? hp)).2.2 i hi
    exact ⟨.inr (.inl this), fun _ ↦ .inl this⟩

/-- **The regions of a cut are new ones**, all but the frame. -/
theorem Regs.fresh (h : Ok L.F x) (hf : Fixed x.m0 L.F g) (hs : Shape L rx own B) (hr : Regs x L rx own g) {d : MachineData}
    (hfx : ∀ q, x.Fix q → (d.dmem.get? q).isSome) (how : ∀ q, x.Own q → (d.dmem.get? q).isSome) : Fresh2 x.m0 d (x.Out L.F) B g 1 := by
  have hfr : ∀ p ∈ L.ro ++ rx, ∀ i < L.F + 8, ∀ j < p.2, g 17 + BitVec.ofNat 64 i ≠ g p.1 + BitVec.ofNat 64 j := fun p hp i hi j hj e ↦
    (h.off _ (h.frameB hf hi).1).1 (e ▸ (hr.ro p hp).2.2 j hj)
  have hfw : ∀ p ∈ own, ∀ i < L.F + 8, ∀ j < p.2, g 17 + BitVec.ofNat 64 i ≠ g p.1 + BitVec.ofNat 64 j := fun p hp i hi j hj e ↦
    (h.off _ (h.frameB hf hi).1).2 (e ▸ (hr.own.reg p hp).2.2 j hj)
  have hrw : ∀ p ∈ L.ro ++ rx, ∀ p' ∈ own, ∀ i < p.2, ∀ j < p'.2, g p.1 + BitVec.ofNat 64 i ≠ g p'.1 + BitVec.ofNat 64 j :=
    fun p hp p' hp' i hi' j hj e ↦ h.apart _ ((hr.ro p hp).2.2 i hi') (e ▸ (hr.own.reg p' hp').2.2 j hj)
  have sym : ∀ {a b : BitVec 64} {n n' : Nat}, Apart a n b n' → Apart b n' a n := fun h ↦ by unfold Apart at h ⊢; omega
  intro r hr1 b n hb
  rcases hs.regions hb with ⟨h0, -⟩ | ⟨-, hro, hbo, p, hp, rfl, rfl⟩ | ⟨i1, p, er, hro, hbo, hp1, rfl, rfl⟩
  · omega
  · obtain ⟨hw, hn, hR⟩ := hr.ro p hp
    refine ⟨fun i hi' ↦ hfx _ (hR i hi'), hw, fun r2 b2 n2 hne hb2 hor ↦ ?_, fun _ i hi' ho ↦ ?_, fun hm ↦ absurd hm hbo⟩
    · rcases hs.regions hb2 with ⟨-, -, -, rfl, rfl⟩ | ⟨-, hro2, -⟩ | ⟨i2, p', -, -, -, hp', rfl, rfl⟩
      · exact apart_of hn (by omega) fun i hi1 j hj ↦ (hfr p hp j hj i hi1).symm
      · exact absurd hor (by simp [hro, hro2])
      · have hp' := List.mem_of_getElem? hp'
        exact apart_of hn (hr.own.reg p' hp').2.1 (hrw p hp p' hp')
    · rcases ho with ho | ⟨h1, h2⟩
      · exact h.apart _ (hR i hi') ho
      · exact (h.off _ ((h.scrR _).2 ⟨h1, by omega⟩)).1 (hR i hi')
  · have hp := List.mem_of_getElem? hp1
    obtain ⟨hw, hn, hW⟩ := hr.own.reg p hp
    refine ⟨fun i hi' ↦ how _ (hW i hi'), hw, fun r2 b2 n2 hne hb2 hor ↦ ?_, fun hm ↦ absurd hbo hm, fun _ i hi' ↦ .inl (.inl (hW i hi'))⟩
    rcases hs.regions hb2 with ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, -, p', hp', rfl, rfl⟩ | ⟨i2, p', e2, -, -, hp2, rfl, rfl⟩
    · exact apart_of hn (by omega) fun i hi1 j hj ↦ (hfw p hp j hj i hi1).symm
    · exact apart_of hn (hr.ro p' hp').2.1 fun i hi1 j hj ↦ (hrw p' hp' p hp j hj i hi1).symm
    · obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp hp1
      obtain ⟨l2, e2'⟩ := List.getElem?_eq_some_iff.mp hp2
      have hpw := List.pairwise_iff_getElem.mp hr.own.apart
      rcases Nat.lt_trichotomy i1 i2 with hl | hl | hl
      · have := hpw i1 i2 l1 l2 hl; rwa [e1, e2'] at this
      · exact absurd (by rw [er, e2, hl]) hne
      · have := hpw i2 i1 l2 l1 hl; rw [e1, e2'] at this; exact sym this

/-! ## The steps -/

section
variable [Host] {k : Nat} {A : Cut2} {rxA ownA : List (Nat × Nat)} {G : Nat → BitVec 64} {P P' : (Nat → BitVec 64) → DataMem → Prop} {st st' : MachineState}

/-- The bytes of a cut's frame are the call's stack. -/
theorem Ok.limF (h : Ok L.F x) (hA : Shape L rxA ownA A) (hf : Fixed x.m0 L.F g) {q : BitVec 64} (hq : InLim (A.envAt k g st.data) [(0, 0, L.F)] q) :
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

/-- **An edge between two cuts.** What holds of memory then (`hP`) follows from the walk's state and from what it did not write: the bytes off the call's stack and
off the ranges `own` (`lim`) are as they were. -/
theorem step (h : Ok L.F x) (hC : ConOk x L G) (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G P) g st) (hsA : Shape L rxA ownA A) (hoA : OwnOk x ownA g)
    (hsB : Shape L rx own B) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : edge L σ A B S lim = true) (hlim : ∀ r ∈ lim, ∀ b n, (A.regions g)[r.1]? = some (b, n) → r.2.2 ≤ n)
    (hx : ∀ p ∈ rx, Reg x.Fix (gOf σ (A.envAt k g st.data) p.1) p.2) (ho : OwnOk x own (gOf σ (A.envAt k g st.data)))
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : (∀ q, ¬ scratch x.m0 x.S q → ¬ InLim (A.envAt k g st.data) lim q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      P' (gOf σ (A.envAt k g st.data)) st'.data.dmem) :
    At2 k x.m0 L.F (x.Out L.F) noH B (PB x L.N G P') (gOf σ (A.envAt k g st.data)) st' := by
  simp only [edge, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  have hp := hA.p
  have hwl : writesWithin S ((0, 0, L.F) :: lim) = true := by
    unfold edgeOkF at h1
    simp only [Bool.and_eq_true] at h1
    exact h1.1.1.2
  have h18 : σ.all (fun q ↦ Nat.ble 18 q.1) = true := by
    unfold edgeOkF at h1
    simp only [Bool.and_eq_true] at h1
    exact h1.1.1.1.1.1.1.1.1.2
  have hc : ∀ j, 18 ≤ j → j < L.N → gOf σ (A.envAt k g st.data) j = G j := fun j h1 h3 ↦ (gOf_low h2 _ h3).trans (hp.con j h1 h3)
  -- the written bytes of the own regions are own bytes
  have hown : ∀ q, InLim (A.envAt k g st.data) lim q → x.Own q := by
    rintro q ⟨r, hr, bb, sz, hb, e1, e2⟩
    have hbo := List.all_eq_true.mp h4 r hr
    rw [List.contains_eq_mem, decide_eq_true_eq] at hbo
    have hle := hlim r hr bb sz hb
    rcases hsA.regions (g := g) hb with ⟨-, -, hn, -⟩ | ⟨-, -, hn, -⟩ | ⟨i, p, -, -, -, hp, rfl, rfl⟩
    · exact absurd hbo hn
    · exact absurd hbo hn
    · obtain ⟨hw, -, hW⟩ := hoA.reg p (List.mem_of_getElem? hp)
      obtain ⟨o, ho, rfl⟩ := addr_of_range (b := g p.1) (a := q) (n := p.2) (by omega) (by omega)
      exact hW o ho
  have hso := hm.sameOutside_within hA.wf hwl
  have hsame : ∀ q, ¬ scratch x.m0 x.S q → ¬ InLim (A.envAt k g st.data) lim q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦
    hso q fun hq ↦ by
      rcases inLim_append.mp (show InLim (A.envAt k g st.data) ([(0, 0, L.F)] ++ lim) q from hq) with hq | hq
      · exact h1 (h.limF hsA hA.fixed hq)
      · exact h2 hq
  have hkp := hm.kept_ro hA.wf
  have hfx : ∀ q, x.Fix q → st'.data.dmem.get? q = x.m0.dmem.get? q := fun q hq ↦
    (hsame q (fun hs ↦ (h.off q (LibcWitness.scratch_scratchRet hs)).1 hq) fun hl ↦ h.apart q hq (hown q hl)).trans (hp.fix q hq)
  have hmo : ∀ q, x.Own q → (st'.data.dmem.get? q).isSome := fun q hq ↦ hkp q (hp.map q hq)
  have hf : Fixed x.m0 L.F (gOf σ (A.envAt k g st.data)) := hA.fixed.of_low fun j hj ↦ gOf_low h18 _ hj
  refine hA.nextFO hm hpc h1 ((regs_of hC hc hx ho).fresh h hf hsB (fun q hq ↦ by rw [hfx q hq]; exact h.fixMap q hq) hmo) hal hbd (fun q hq ↦ ?_)
    ⟨hm.df.trans hp.df, hc, hfx, hmo,
    fun q h1 h2 ↦ (hsame q (fun hs ↦ h2 (LibcWitness.scratch_scratchRet hs)) fun hl ↦ h1 (hown q hl)).trans (hp.off q h1 h2), hP hsame⟩
  rcases hq with hq | hq
  · rw [hsA.dirty] at hq
    rcases inLim_append.mp (show InLim (A.envAt k g st.data) ([(0, 0, L.F), (0, 0, L.F)] ++ lim) q from hq) with hq | hq
    · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (by simp [h3]) hq)
    · exact .inr (.inr (.inl (.inl (hown q hq))))
  · exact hq.elim

/-- **The same state at a cut that writes its registers in another way**: `regs` and `aliases` are what they are in the cut's environment. -/
theorem reAt (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G P) g st) {regs : List (Reg64 × Sym)} {al : List (Sym × Nat × Int)} (hv : A.vregs = [])
    (hb : A.bounds = []) (hl : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hr : ∀ p ∈ regs, st.data.regs.get64 p.1 = p.2.eval (A.envAt k g st.data))
    (ha : ∀ p ∈ al, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) :
    At2 k x.m0 L.F (x.Out L.F) noH { A with regs := regs, aliases := al } (PB x L.N G P) g st :=
  { hA with
    m := Cut2.match_of (c := { A with regs := regs, aliases := al }) hr (fun w hw i hi ↦ hA.m.known w hw i hi) hl ha
      (fun p hp ↦ by rw [show ({ A with regs := regs, aliases := al } : Cut2).vregs = [] from hv] at hp; cases hp)
      fun p hp ↦ by rw [show ({ A with regs := regs, aliases := al } : Cut2).bounds = [] from hb] at hp; cases hp }

/-- **A walk from a cut, each leaf by its check.** -/
theorem walkAt {tr : MachineState → (MachineState → Prop) → Prop} (hl : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) {code : List Directive}
    (hp : Placed code k) (h : Ok L.F x) (hC : ConOk x L G) (hsA : Shape L rxA ownA A) (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G P) g st)
    (hx : ∀ p ∈ rxA, Reg x.Fix (g p.1) p.2) (hw : OwnOk x ownA g) {jt : List (Nat × Nat)} {cuts : List Nat} {ok : Leaf → Bool}
    (hrun : leafAt (run code jt cuts A.i A.S) ok = true)
    (hret : ∀ lf, ok lf = true → lf.stop.RetOk (A.envAt k g st.data) k) {R : MachineState → Prop}
    (cont : ∀ lf st', ok lf = true → Match (A.envAt k g st.data) lf.S st'.data → CondsOk (A.envAt k g st.data) lf.conds →
      lf.stop.Ok (A.envAt k g st.data) k st' → Eventually tr R st') : Eventually tr R st := by
  obtain ⟨lv, hr, hlv⟩ := leafAt_spec hrun
  exact At2.walkR (fun s P h ↦ .single (hl s P h)) hp hA ((regs_of hC hA.p.con hx hw).cutIn h hA.fixed hsA) hr (allOf_of fun lf hlf ↦ hret lf (hlv lf hlf))
    (allOf_of fun lf hlf st' ⟨hm, hc, hpc⟩ ↦ cont lf st' (hlv lf hlf) hm hc hpc)

/-- **The facts of a cut replaced** by what follows from them. -/
theorem weaken (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G P) g st) (hq : P g st.data.dmem → P' g st.data.dmem) :
    At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G P') g st := { hA with p := { hA.p with p := hq hA.p.p } }

end

end

/-! ## The entry and the return -/

@[expose] public section

/-- The entry's registers, each its ghost, RSP at the end of the frame. -/
def entryRegs (F : Nat) : List (Reg64 × Sym) := allRegs.map fun r ↦ (r, if r == .rsp then .ptr 0 F else .var r.idx)

/-- **The cut at the entry.** -/
def Lay.entry (L : Lay) (al : List (Sym × Nat × Int)) (bd : List (Sym × Nat)) : Cut2 :=
  L.cut 0 [] [] (entryRegs L.F) [] [⟨0, L.F, 8, .var 16⟩] al bd

/-- The ghosts at the entry: the machine's, then the constants. -/
def g0 (x : Fx) (F : Nat) (G : Nat → BitVec 64) (j : Nat) : BitVec 64 := if j < 18 then fixedG x.m0 F j else G j

end

public section

variable [Host] {x : Fx} {L : Lay} {k : Nat} {G : Nat → BitVec 64}

omit [Host] in
theorem g0_fixed (x : Fx) (F : Nat) (G : Nat → BitVec 64) : Fixed x.m0 F (g0 x F G) := by
  have e : ∀ j < 18, g0 x F G j = fixedG x.m0 F j := fun j hj ↦ ite_eq_left hj
  refine ⟨fun r ↦ (e r.idx (by cases r <;> decide)).trans (fixedG_reg _ _ r), e 16 (by decide), ?_⟩
  rw [e 17 (by decide)]
  exact BitVec.sub_add_cancel _ _

omit [Host] in
/-- **The frame is data memory**, at the entry. -/
theorem Ok.frameMap {F : Nat} (h : Ok F x) {g : Nat → BitVec 64} (hf : Fixed x.m0 F g) {i : Nat} (hi : i < F + 8) :
    (x.m0.dmem.get? (g 17 + BitVec.ofNat 64 i)).isSome := by
  have h1 := (h.scrR _).1 (h.frameB hf hi).1
  have hr := h.rsp
  obtain ⟨o, ho, e⟩ := addr_of_range (b := rspOf x.m0 - BitVec.ofNat 64 x.S) (n := x.S + 8) (a := g 17 + BitVec.ofNat 64 i)
    (by rw [toNat_sub hr.1]; exact h1.1) (by rw [toNat_sub hr.1]; omega)
  rw [e]; exact h.stk.2.2 o ho

/-- **A cut whose regions are all new** but the frame: its environment, and no region in the outer memory. -/
theorem wf_new {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} (h : Ok L.F x) (hf : Fixed x.m0 L.F g) (hsh : Shape L [] [] B)
    (hmapF : ∀ i < L.F + 8, (d.dmem.get? (g 17 + BitVec.ofNat 64 i)).isSome) (hfr : Fresh2 x.m0 d (x.Out L.F) B g 1) :
    (B.envAt k g d).WFRo ∧ ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.regions g)[r]? = some (b, n) → r ∉ B.born → ∀ i < n, ¬ x.Out L.F (b + BitVec.ofNat 64 i) := by
  have hrsp := h.rsp
  have hfb := h.fb hf
  have frame : ∀ {r bb n}, (B.regions g)[r]? = some (bb, n) → r < 1 → bb = g 17 ∧ n = L.F + 8 ∧ r = 0 :=
    fun {r bb n} hb hr ↦ by
      rcases hsh.regions hb with ⟨h0, -, -, h1, h2⟩ | ⟨h0, -⟩ | ⟨i, p, -, -, -, h0, -⟩
      · exact ⟨h1, h2, h0⟩
      · omega
      · cases h0
  refine ⟨⟨fun r bb n hb ↦ ?_, fun r bb n hb i hi ↦ ?_, fun r r' bb bb' n n' hro hne hb hb' ↦ ?_⟩, fun r bb n hb hbo i hi ho ↦ ?_⟩
  · by_cases hr : r < 1
    · obtain ⟨rfl, rfl, -⟩ := frame hb hr; omega
    · exact (hfr r (by omega) bb n hb).2.1
  · by_cases hr : r < 1
    · obtain ⟨rfl, rfl, -⟩ := frame hb hr; exact hmapF i hi
    · exact (hfr r (by omega) bb n hb).1 i hi
  · by_cases hr : r < 1
    · obtain ⟨-, -, rfl⟩ := frame hb hr
      have := (hfr r' (by omega) bb' n' hb').2.2.1 0 bb n hne hb (.inr hro)
      unfold Apart at this; omega
    · have := (hfr r (by omega) bb n hb).2.2.1 r' bb' n' (Ne.symm hne) hb' (.inl hro)
      unfold Apart at this; omega
  · by_cases hr : r < 1
    · obtain ⟨rfl, rfl, -⟩ := frame hb hr
      have h1 := h.frameB hf hi
      rcases ho with ho | ⟨-, ho⟩
      · exact (h.off _ h1.1).2 ho
      · rw [h1.2] at ho; omega
    · exact (hfr r (by omega) bb n hb).2.2.2.1 hbo i hi ho

/-- **The entry is at the entry's cut**, where memory holds the words. -/
theorem enter (h : Ok L.F x) (hC : ConOk x L G) {al : List (Sym × Nat × Int)} {bd : List (Sym × Nat)}
    (hW : ∀ w ∈ L.words, ∀ i < w.n, x.m0.dmem.get? (((L.entry al bd).envAt k (g0 x L.F G) x.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval ((L.entry al bd).envAt k (g0 x L.F G) x.m0)) i))
    (hlab : ∀ p ∈ L.labs, ((L.entry al bd).envAt k (g0 x L.F G) x.m0).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ al, p.1.eval ((L.entry al bd).envAt k (g0 x L.F G) x.m0) =
      ((L.entry al bd).envAt k (g0 x L.F G) x.m0).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hbd : ∀ p ∈ bd, (p.1.eval ((L.entry al bd).envAt k (g0 x L.F G) x.m0)).toNat < p.2) :
    At2 k x.m0 L.F (x.Out L.F) noH (L.entry al bd) (PB x L.N G fun _ d ↦ d = x.m0.dmem) (g0 x L.F G) ⟨x.m0, Host.addrOf k⟩ := by
  have hsh : Shape L [] [] (L.entry al bd) := Lay.cut_shape ..
  have hf := g0_fixed x L.F G
  have hc : ∀ j, 18 ≤ j → j < L.N → g0 x L.F G j = G j := fun j h1 _ ↦ ite_eq_right (by omega)
  have hr : Regs x L [] [] (g0 x L.F G) := regs_of hC hc (by simp) ⟨by simp, .nil⟩
  have hfr := hr.fresh h hf hsh (d := x.m0) h.fixMap h.ownMap
  have hrsp := h.rsp
  have hroom := h.room
  have hfb := h.fb hf
  have hmapF : ∀ i < L.F + 8, (x.m0.dmem.get? (g0 x L.F G 17 + BitVec.ofNat 64 i)).isSome := fun i hi ↦ h.frameMap hf hi
  obtain ⟨hwf, hout⟩ := wf_new (k := k) h hf hsh hmapF hfr
  have hb0 : ((L.entry al bd).envAt k (g0 x L.F G) x.m0).regions[0]? = some (g0 x L.F G 17, L.F + 8) := rfl
  refine ⟨rfl, hf, hwf, Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) hlab hal (fun p hp ↦ (by cases hp)) hbd, Kept.refl _,
    SameOutside.refl _ _, hout, fun r hr ↦ (by cases hr), ⟨h.df, hc, fun _ _ ↦ rfl, h.ownMap, fun _ _ _ ↦ rfl, rfl⟩⟩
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

/-- **The return**: the caller's registers, and memory as at the last cut. -/
theorem leave {A : Cut2} {P : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G P) g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt k g st.data))) (hok : exitOk L.F A.toCut S a [] = true) :
    st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧ (∀ r, calleeSaved r = true → st'.data.regs.get64 r = x.m0.regs.get64 r) ∧
      st'.data.df = false ∧ st'.data.dmem = st.data.dmem := by
  obtain ⟨e1, e2, e3⟩ := hA.fixed.exit hm hpc hok
  have hw : writesWithin S [] = true := by
    have := hok
    simp only [exitOk, Bool.and_eq_true] at this
    exact this.2
  refine ⟨e1, e2, e3, hm.df.trans hA.p.df, Std.ExtHashMap.ext_getElem? fun q ↦ ?_⟩
  rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
  exact hm.sameOutside_within hA.wf hw q fun ⟨_, h, _⟩ ↦ by cases h

end

end ProverX64V3Clmul.Whir.FnWalk
