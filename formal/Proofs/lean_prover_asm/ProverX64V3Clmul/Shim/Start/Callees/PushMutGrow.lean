module

import ProverAsm.Runtime.X64.CallRuleTac
public import ProverX64V3Clmul.Shim.Start.Callees.PushMut
public meta import ProverX64V3Clmul.Shim.Start.Callees.PushMut
public import ProverX64V3Clmul.Shim.Callees.PushGrow
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Callees
public import ProverX64V3Clmul.Runtime.Ghost.Fns
public import ProverX64V3Clmul.Runtime.Common
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceKrowPushMut
import Elf.X64.Sym.Cfg.RtPost
public meta import Bridge.ProverX64V3Clmul.Code.Execute.TraceKrowPushMut

/-!
# `Vec<T>::push_mut` when `grow_one` is live: `Vec<Vec<Krow>>`'s copy

`push_mut_gen` (`PushMut.lean`) proves a copy of `push_mut` on a `Vec` with room, its `grow_one`
dead. `walk::<Segment>`'s KECCAK row pushes a new chunk onto its table's chunks' `Vec` through
`Vec<Vec<Krow>>::push_mut`, and that `Vec` is never reserved: when it is full, `push_mut` calls
`grow_one` (`GrowOneSpecFor`), which doubles its capacity into a new block. `push_grow_gen` proves
`PushGrowSpecFor` (`Shim/Callees/PushGrow.lean`) of such a copy from its walks' checks, `grow_one`'s
contract and its stack:

- the `Vec` with room: `push_mut_run`, `push_mut_gen`'s run with the hole left alone (`room_pre`,
  `room_post`);
- the `Vec` full: from the entry, the call of `grow_one` (`At2.callS`) to `post` at directive 11,
  the frame, the `Vec` and the element, the `Vec`'s first 16 bytes `grow_one`'s; there the state is
  taken as a new entry memory `m1` (`At2.rebase`), from which `to_slot_of` and `slot_exit` run as
  in `push_mut_gen`, with the runtime `grow_one` left (`full_run`); the two runs' `RtPost`s
  compose (`rtPost_trans`), and so do their `HoleKept`s, `grow_one`'s from its `GrowOnePostFor`.

The only panic in `grow_one` is its capacity overflow (and `handle_error`, an allocation failure):
both are stop entries of `grow_one`'s `SpecOrStop`.

`Vec<Vec<Krow>>::push_mut` (24-byte elements) is the same code as `push_mut::<Vec<F192>>`, its
`grow_one` `RawVec<Vec<Drow>>::grow_one` (`krowC`, `krowPushMut_spec`).
-/

namespace ProverX64V3Clmul.Shim.Start.PushMut

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees
open ProverX64V3Clmul.Shim.Callees.PushGrow (PushPre PushPost)
open ProverX64V3Clmul.Execute.SegWalk (GrowIn GrowOneE)
open ProverX64V3Clmul.Execute.SegWalk.Keccak (PushIn)
open ProverAsm.Statement.TranscriptTier (Region InRegions Disjoint stackRegion NotOwned VecHdr VecHdrAt
  BlocksLive Moved)
open ProverAsm.Statement.RawVec (GrowOnePreFor GrowOnePostFor RawVecAt)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Runtime.LibcWitness (wordOf_lt)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat toNat_off unm_of_kept)
open ProverX64V3Clmul.Runtime (retOf_congr bytesOf_congr)

set_option Elab.async false

/-! ## The cut after `grow_one` -/

@[expose] public section

/-- **After `grow_one`** (directive 11): as `slot` without the slot. -/
def post (size : Nat) : Cut2 where
  i := 11
  rs := [(17, 40), (Reg64.rdi.idx, 24), (Reg64.rsi.idx, size)]
  regs := (.rsp, .ptr 0 8) :: (.r14, .ptr 1 0) :: (.rbx, .ptr 2 0) :: (.r15, .var 21) :: keep
  words := pushW
  dirty := [(0, 0, 32)]
  ro := [2]

/-- The ghost the call keeps: the length. -/
def σP : List (Nat × Sym) := [(21, .load 1 16 8)]

/-- From `post` to `slot`: ghost 20 the slot of the length, ghost 21. -/
def σQ (off : Sym → Sym) : List (Nat × Sym) := [(20, slotAt off (.var 21))]

/-- **What `push_grow_gen` needs of a copy besides `Copy.Ok`**: the call leaf's RSP, RDI and
writes, its edge through `grow_one` to `post`, and `post`'s edge to `slot`. -/
structure Copy.GrowOk (c : Copy) : Prop where
  rsp1 : c.SE1.reg .rsp = some (.ptr 0 0)
  rdi1 : c.SE1.reg .rdi = some (.ptr 1 0)
  w1 : writesWithin c.SE1 [(0, 0, 32)] = true
  v1 : ∀ i < 24, findWrite 1 i c.SE1.mem = none
  call : callOk2 σP [] [] (entry c.size) (post c.size) 3 c.SE1 [(0, 0, 32)] [(1, 0, 16)] [] = true
  cov1 : ((entry c.size).dirty ++ [(0, 0, 32)]).all (covered σP [] (entry c.size) (post c.size)) =
    true
  slot : SlotFrom c (σQ c.off) (post c.size) (post c.size).S

end

/-! ## Words, bytes and ranges -/

section
variable {d : DataMem} {a : BitVec 64} {h : VecHdr} {len : Nat}

/-- The `Vec`'s three words. -/
theorem fields_of (hv : VecHdrAt d a h len) :
    fieldOf d a 0 = h.cap.toNat ∧ fieldOf d a 1 = h.ptr.toNat ∧ fieldOf d a 2 = len := by
  refine ⟨?_, hv.2.1.2, hv.2.2.1.2⟩
  show ProverAsm.Runtime.wordOf d (a + 0#64) 8 = _
  rw [BitVec.add_zero]
  exact hv.1.2

/-- The `Vec`'s 24 bytes are data memory. -/
theorem mapped24 (hv : VecHdrAt d a h len) : Mapped d a 24 := fun i hi ↦ by
  rcases Nat.lt_or_ge i 8 with h1 | h1
  · exact hv.1.1 i h1
  rcases Nat.lt_or_ge i 16 with h2 | h2
  · have := hv.2.1.1 (i - 8) (by omega)
    rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add,
      show 8 + (i - 8) = i by omega] at this
  · have := hv.2.2.1.1 (i - 16) (by omega)
    rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add,
      show 16 + (i - 16) = i by omega] at this

/-- A `Vec` from its three words. -/
theorem hdrAt_of {h' : VecHdr} (hm : Mapped d a 24) (h0 : fieldOf d a 0 = h'.cap.toNat)
    (h1 : fieldOf d a 1 = h'.ptr.toNat) (h2 : fieldOf d a 2 = len) (hle : len ≤ h'.cap.toNat) :
    VecHdrAt d a h' len := by
  refine ⟨⟨fun i hi ↦ hm i (by omega), ?_⟩, ⟨fun i hi ↦ ?_, h1⟩, ⟨fun i hi ↦ ?_, h2⟩, hle⟩
  · have : fieldOf d a 0 = ProverAsm.Runtime.wordOf d a 8 := by
      show ProverAsm.Runtime.wordOf d (a + 0#64) 8 = _
      rw [BitVec.add_zero]
    rw [← this, h0]
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]; exact hm _ (by omega)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]; exact hm _ (by omega)

/-- The block of a `Vec` with a nonzero capacity. -/
theorem block_of {size : Nat} (h0 : h.cap.toNat ≠ 0) :
    h.block size = [(h.ptr, size * h.cap.toNat)] := by
  have : h.cap ≠ 0 := fun he ↦ h0 (by rw [he]; rfl)
  unfold VecHdr.block
  split
  · next he => exact absurd he this
  · rfl

end

/-- A `Vec`'s words in two memories that agree on its 24 bytes. -/
theorem fieldOf_congr {d d' : DataMem} {a : BitVec 64}
    (h : ∀ i < 24, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) (j : Nat)
    (hj : j < 3) : fieldOf d' a j = fieldOf d a j :=
  wordOf_congr fun i hi ↦ by rw [addr_add]; exact h _ (by omega)

/-- A word of `n < 2^64` as a `BitVec` and back. -/
theorem ofNat_toNat' (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `Apart` is symmetric. -/
theorem apart_symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := h.symm

/-- **Two ranges apart by their bytes' kinds**: each byte of the first has `P`, none of the
second's. -/
theorem apart_of_kind {P : BitVec 64 → Prop} {p q : BitVec 64} {n m : Nat} (hq : NoWrap q m)
    (hn : 0 < n) (hm : 0 < m) (hP : ∀ i < n, P (p + BitVec.ofNat 64 i))
    (hQ : ∀ i < m, ¬P (q + BitVec.ofNat 64 i)) : Apart p n q m :=
  apart_of_disj hq hn hm fun i hi hin ↦ by
    obtain ⟨j, hj, he⟩ := inRange_exists' hq hin
    exact hQ j hj (he ▸ hP i hi)

/-- The bytes `xs ++ ys` from `a`. -/
theorem bytesAt_append' {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} (hx : BytesAt d a xs)
    (hy : BytesAt d (a + BitVec.ofNat 64 xs.length) ys) : BytesAt d a (xs ++ ys) := fun i hi ↦ by
  rw [List.length_append] at hi
  rcases Nat.lt_or_ge i xs.length with h | h
  · rw [List.getElem_append_left h]; exact hx i h
  · rw [List.getElem_append_right h]
    have := hy (i - xs.length) (by omega)
    rwa [addr_add, show xs.length + (i - xs.length) = i by omega] at this

/-- **Two runtime calls in a row**, the second with RSP where the first began and no more stack; what the second is given, `G2`, was the runtime's at the
start, not data memory, or in the first's gift. The run loses no byte (`Kept`). -/
theorem rtPostRel_trans [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ1 σ2 : RtState} {G G2 Gr Gr2 Gr' : BitVec 64 → Prop} {m0 m1 m2 : MachineData}
    (h1 : RtPostRel rt S σ0 σ1 G Gr m0 m1) (h2 : RtPostRel rt S σ1 σ2 G2 Gr2 m1 m2) (hk : Kept m0.dmem m1.dmem) (hk2 : Kept m1.dmem m2.dmem)
    (hrsp : rspOf m1 = rspOf m0) (hG : ∀ a, G2 a → σ0.own a ∨ (m0.dmem.get? a).isNone ∨ G a) : RtPostRel rt S σ0 σ2 G Gr' m0 m2 := by
  have hunm : ∀ a, (m1.dmem.get? a).isNone → (m0.dmem.get? a).isNone := fun a h ↦ by
    cases h0 : m0.dmem.get? a with
    | none => rfl
    | some _ =>
      have := hk a (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  have hown : ∀ a, σ1.own a → σ0.own a ∨ (m0.dmem.get? a).isNone ∨ G a := h1.2.2.2.2.1
  have hin : ∀ {a}, σ0.own a ∨ (m0.dmem.get? a).isNone ∨ G a → σ0.own a ∨ scratch m0 S a ∨ G a ∨ (m0.dmem.get? a).isNone := fun h ↦
    h.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inr (.inr h))) fun h ↦ .inr (.inr (.inl h))
  refine ⟨⟨fun r hr ↦ (h2.1.1 r hr).trans (h1.1.1 r hr), fun a _ h ↦ hk2 a (hk a h)⟩, h2.2.1, h2.2.2.1,
    h1.2.2.2.1.trans h2.2.2.2.1 |>.mono fun a h ↦ ?_, fun a ha ↦ ?_, h2.got,
    h2.threads.1.trans h1.threads.1, h2.threads.2.trans h1.threads.2⟩
  · rcases h with h | (h | h | h | h)
    · exact h
    · exact hin (hown a h)
    · exact .inr (.inl (by unfold scratch at h ⊢; rwa [hrsp] at h))
    · exact hin (hG a h)
    · exact .inr (.inr (.inr (hunm a h)))
  · rcases h2.2.2.2.2.1 a ha with h | h | h
    · exact hown a h
    · exact .inr (.inl (hunm a h))
    · exact hG a h

/-- `RtPostRel` of a run that loses no byte, with a larger gift. -/
theorem rtPostRel_mono [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {G G' Gr Gr' : BitVec 64 → Prop} {m m' : MachineData}
    (h : RtPostRel rt S σ σ' G Gr m m') (hk : Kept m.dmem m'.dmem) (hG : ∀ a, G a → G' a) : RtPostRel rt S σ σ' G' Gr' m m' :=
  ⟨⟨h.1.1, fun a _ ↦ hk a⟩, h.2.1, h.2.2.1, h.2.2.2.1.mono fun a h ↦ h.imp id fun h ↦ h.imp id fun h ↦ h.imp (hG a) id,
    fun a ha ↦ (h.2.2.2.2.1 a ha).imp id fun h ↦ h.imp id (hG a), h.got, h.threads⟩

/-! ## A new entry memory -/

section
variable [Host] {k fsz : Nat} {m0 : MachineData} {Out Out' : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The state at a cut as a new entry memory**: at a cut without born regions, the function's
state from `m0` with `st`'s memory in place of `m0`'s, the return address as at `m0`; every region
none of `Out'`'s bytes. -/
theorem At2.rebase (hA : At2 k m0 fsz Out H c P g st) (hb : c.born = [])
    (hret : ∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j))
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) →
      ∀ i < n, ¬Out' (b + BitVec.ofNat 64 i))
    (hP : P' g st.data) :
    At2 k { m0 with dmem := st.data.dmem } fsz Out' H' c P' g st where
  pc := hA.pc
  fixed := ⟨hA.fixed.regs, by
      rw [hA.fixed.ret]
      unfold word
      rw [loadInt_congr fun j hj ↦ (hret j hj).symm]
      rfl, hA.fixed.base⟩
  wf := hA.wf
  m := hA.m
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer := fun r b n hr _ ↦ hout r b n hr
  born := by rw [hb]; intro r hr; cases hr
  p := hP

end

/-! ## The `Vec` with room -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {m0 : MachineData} {size : Nat}
  {h : VecHdr} {len : Nat} {e : List UInt8}

/-- What `PushPre` gives: the function's precondition on the `Vec` and the element, the `Vec`'s
words, its block live, the block apart from the stack and the objects (`OldOk`). -/
structure PF (size : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr) (len : Nat)
    (e : List UInt8) (m0 : MachineData) : Prop where
  fpre : FPre rt S σ (objs size) m0
  hdr : VecHdrAt m0.dmem (vecA m0) h len
  capB : size * h.cap.toNat < 2 ^ 63
  bl : BlocksLive σ m0.dmem (h.block size)
  len : e.length = size
  bytes : BytesAt m0.dmem (reg m0 .rsi) e
  old : OldOk S (objs size) (h.block size) m0
  aVX : Apart (vecA m0) 24 (reg m0 .rsi) size
  aVS : Apart (vecA m0) 24 (rspOf m0 - BitVec.ofNat 64 S) (S + 8)

theorem pf_of (hpre : PushPre size rt S σ h len e m0) : PF size rt S σ h len e m0 := by
  obtain ⟨hdf, hrt, hv, hcap, hbl, hlen, hby, ⟨hnw, hpw⟩, hno, hga, hgx⟩ := hpre
  simp only [List.mem_cons, forall_eq_or_imp, List.pairwise_cons] at hnw hpw
  obtain ⟨nV, nX, -, nB⟩ := hnw
  obtain ⟨⟨aVX, aVS, aVB⟩, ⟨aXS, aXB⟩, aSB, -⟩ := hpw
  refine ⟨⟨hdf, hrt, ?_, ?_⟩, hv, hcap, hbl, hlen, hby, ?_, aVX, aVS⟩
  · intro o ho
    simp only [objAddrs, objs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at ho
    rcases ho with rfl | rfl
    · exact ⟨mapped24 hv, nV, aVS, fun i hi h ↦ hno _ ⟨_, List.mem_cons_self, inRange_add nV hi⟩ h,
        fun l hl i hi hin ↦ hga l hl i hi hin⟩
    · refine ⟨fun i hi ↦ ?_, nX, aXS, fun i hi h ↦ hno _ ⟨_, List.mem_cons_of_mem _
        List.mem_cons_self, inRange_add nX hi⟩ h, hgx⟩
      rw [hby i (by rw [hlen]; exact hi)]; rfl
  · simp only [objAddrs, objs, List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
      implies_true]
    exact aVX
  · intro r hr
    refine ⟨nB r hr, apart_symm (aSB r hr), fun o ho ↦ ?_⟩
    simp only [objAddrs, objs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at ho
    rcases ho with rfl | rfl
    · exact apart_symm (aVB r hr)
    · exact apart_symm (aXB r hr)

/-- **`push_mut_gen`'s precondition** of a `Vec` with room. -/
theorem room_pre (hpre : PushPre size rt S σ h len e m0) (hlt : len < h.cap.toNat) :
    Pre size rt S σ e m0 := by
  have F := pf_of hpre
  obtain ⟨f0, f1, f2⟩ := fields_of F.hdr
  have hB := block_of (size := size) (h := h) (by omega)
  have hbl := F.bl _ (by rw [hB]; exact List.mem_cons_self)
  obtain ⟨nB, aBS, aBO⟩ := F.old _ (by rw [hB]; exact List.mem_cons_self)
  have aBV := aBO (vecA m0, 24) List.mem_cons_self
  have aBX := aBO (reg m0 .rsi, size) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hX : Mapped m0.dmem (reg m0 .rsi) size ∧ NoWrap (reg m0 .rsi) size ∧
      Apart (reg m0 .rsi) size (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      (∀ i < size, ¬σ.own (reg m0 .rsi + BitVec.ofNat 64 i)) ∧ GotApart (reg m0 .rsi) size :=
    F.fpre.2.2.1 (reg m0 .rsi, size) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hV : Mapped m0.dmem (vecA m0) 24 ∧ NoWrap (vecA m0) 24 ∧
      Apart (vecA m0) 24 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      (∀ i < 24, ¬σ.own (vecA m0 + BitVec.ofNat 64 i)) ∧ GotApart (vecA m0) 24 :=
    F.fpre.2.2.1 (vecA m0, 24) List.mem_cons_self
  unfold Pre
  dsimp only
  refine ⟨⟨F.fpre.1, F.fpre.2.1, fun o ho ↦ ?_, List.pairwise_singleton _ _⟩, F.len, F.bytes,
    by rw [f2, f0]; exact hlt, by rw [f0]; exact F.capB, by rw [f1, f0, ofNat_toNat']; exact hbl.1,
    ⟨?_, ?_⟩, fun p ⟨q, hq, hin⟩ ho ↦ ?_, hX.2.2.2.2⟩
  · simp only [objAddrs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    exact hV
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hX.2.1
    · rw [f1, f0, ofNat_toNat']; exact nB
    · exact hV.2.1
    · unfold stackRegion NoWrap; have := F.fpre.2.1.1; unfold StackOk at this
      rw [rsp_sub this.1]; omega
  · rw [f1, f0, ofNat_toNat']
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    exact ⟨⟨apart_symm aBX, F.aVX.symm, hX.2.2.1⟩, ⟨aBV, aBS⟩, F.aVS⟩
  · simp only [List.mem_singleton] at hq
    subst hq
    obtain ⟨i, hi, rfl⟩ := inRange_exists' hX.2.1 hin
    exact hX.2.2.2.1 i hi ho

/-! ## Bytes kept and bytes apart -/

omit [Host] in
/-- A byte from `q` of a range apart from the stack and the return address is neither. -/
theorem not_scratchRet {m : MachineData} {S : Nat} (hst : StackOk m S) {q : BitVec 64} {n i : Nat}
    (hnw : NoWrap q n) (hap : Apart q n (rspOf m - BitVec.ofNat 64 S) (S + 8)) (hi : i < n) :
    ¬scratchRet m S (q + BitVec.ofNat 64 i) := fun h ↦ by
  obtain ⟨h0, h1, -⟩ := hst
  unfold scratchRet at h
  rw [inRange_iff (by rw [rsp_sub h0]; omega), rsp_sub h0, toNat_off hnw hi] at h
  unfold Apart at hap
  rw [rsp_sub h0] at hap
  omega

omit [Host] in
/-- The scratch stack is in the stack and the return address. -/
theorem scratchRet_of {m : MachineData} {S : Nat} {p : BitVec 64} (h : scratch m S p) :
    scratchRet m S p := Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

/-- **A live block's bytes, apart from the stack and from what the call gives, are kept** by a
runtime call. -/
theorem live_kept {rt : Runtime} {S : Nat} {σ σ' : RtState} {G Gr : BitVec 64 → Prop}
    {m m' : MachineData} {p : BitVec 64} {n l : Nat} (hrt : RtPostRel rt S σ σ' G Gr m m')
    (hlive : (p, n) ∈ σ.live) (hla : LiveApart σ m.dmem) (hst : StackOk m S)
    (hS : Apart p n (rspOf m - BitVec.ofNat 64 S) (S + 8)) (hl : l ≤ n)
    (hG : ∀ i < l, ¬G (p + BitVec.ofNat 64 i)) :
    BytesAt m'.dmem p (NativeRustcX64.bytesOf m.dmem p l) := fun i hi ↦ by
  simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
  have hmap := (hla.2.2 _ hlive).1 i (by omega)
  have hnw := (hla.2.2 _ hlive).2.1
  rw [hrt.2.2.2.1 _ fun hx ↦ ?_]
  · simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    revert hmap
    cases m.dmem.get? (p + BitVec.ofNat 64 i) <;> simp
  rcases hx with hx | hx | hx | hx
  · exact hla.1 _ hlive i (by omega) hx
  · exact not_scratchRet hst hnw hS (by omega) (scratchRet_of hx)
  · exact hG i hi hx
  · rw [Option.isNone_iff_eq_none.mp hx] at hmap; cases hmap

omit [Host] in
/-- The bytes a `BytesAt` names. -/
theorem bytesOf_of {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    NativeRustcX64.bytesOf d a bs.length = bs := by
  unfold NativeRustcX64.bytesOf
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [h i h2]
  rfl

omit [Host] in
/-- The length of `bytesOf`. -/
theorem bytesOf_length (d : DataMem) (a : BitVec 64) (n : Nat) :
    (NativeRustcX64.bytesOf d a n).length = n := by
  simp [NativeRustcX64.bytesOf]

omit [Host] in
/-- `Disjoint` of a sublist. -/
theorem disjoint_sub {l l' : List Region} (h : Disjoint l) (hs : l'.Sublist l) : Disjoint l' :=
  ⟨fun r hr ↦ h.1 r (hs.subset hr), h.2.sublist hs⟩

/-! ## The `Vec` with room -/

/-- **`push_mut_run`'s postcondition gives `PushPost`** for a `Vec` with room: nothing moved, the
hole left alone. -/
theorem room_post {align : Nat} (hpre : PushPre size rt S σ h len e m0) (hlt : len < h.cap.toNat)
    (hS : 32 ≤ S) (hpos : 0 < size) {m' : MachineData} (hq : Post size rt S σ e m0 m')
    (hhole : HoleKept m0 m') (hk : Kept m0.dmem m'.dmem) : PushPost size align rt S σ h len e m0 m' := by
  have F := pf_of hpre
  have Fk := facts (room_pre hpre hlt) hS hpos
  obtain ⟨f0, f1, f2⟩ := fields_of F.hdr
  have hB := block_of (size := size) (h := h) (by omega)
  have hmem : (h.ptr, size * h.cap.toNat) ∈ h.block size := by rw [hB]; exact List.mem_cons_self
  have hbl := F.bl _ hmem
  obtain ⟨nB, aBS, aBO⟩ := F.old _ hmem
  replace nB : NoWrap h.ptr (size * h.cap.toNat) := nB
  replace aBS : Apart h.ptr (size * h.cap.toNat) (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := aBS
  have aBV := aBO (vecA m0, 24) List.mem_cons_self
  have hV : Mapped m0.dmem (vecA m0) 24 ∧ NoWrap (vecA m0) 24 ∧
      Apart (vecA m0) 24 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      (∀ i < 24, ¬σ.own (vecA m0 + BitVec.ofNat 64 i)) ∧ GotApart (vecA m0) 24 :=
    F.fpre.2.2.1 (vecA m0, 24) List.mem_cons_self
  have hp0 : ptrB m0 = h.ptr := by rw [ptrB, f1, ofNat_toNat']
  have hc0 : capN m0 = h.cap.toNat := f0
  have hl0 : lenN m0 = len := f2
  obtain ⟨hdf, σ', hrt, hng, hlive, g0', g1', g2', hel⟩ := hq
  have hslot : ∀ p, InRange (h.ptr + BitVec.ofNat 64 (size * len)) size p →
      InRegions (h.block size) p := fun p hp ↦
    ⟨_, hmem, by have := Fk.slot_in (p := p) (by rw [slotB, hp0, hl0]; exact hp); rwa [hp0, hc0] at this⟩
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, -, -, hdj, -⟩ := hpre'
  refine ⟨hdf, σ', h, rtPostRel_mono hrt hk fun p hp ↦ ?_, hdrAt_of (fun i hi ↦ hk _ (mapped24 F.hdr i hi))
    (g0'.trans f0) (g1'.trans f1) (by rw [g2', f2]) hlt, F.capB,
    fun b hb ↦ ⟨hlive ▸ (F.bl b hb).1, fun i hi ↦ hk _ ((F.bl b hb).2.1 i hi), (F.bl b hb).2.2⟩,
    bytesAt_append' (live_kept hrt hbl.1 F.fpre.2.1.2.2.1 F.fpre.2.1.1 aBS
      (Nat.mul_le_mul_left size hlt.le) fun i hi hG ↦ ?_) ?_,
    .inl ⟨rfl, hlive⟩, fun p ⟨q, hq, hin⟩ ho ↦ ?_,
    disjoint_sub hdj (.cons_cons _ (List.sublist_cons_self _ _)), hhole⟩
  · rcases hp with hp | hp
    · exact .inl hp
    · rw [show BitVec.ofNat 64 (fieldOf m0.dmem (reg m0 .rdi) 1) = h.ptr from hp0, f2] at hp
      exact .inr (hslot p hp)
  · rcases hG with hG | hG
    · exact not_in_apart nB hV.2.1 aBV (inRange_add nB (by
        have := Nat.mul_le_mul_left size hlt.le; omega)) hG
    · change InRange (ptrB m0 + BitVec.ofNat 64 (size * lenN m0)) size _ at hG
      have e1 := Fk.slot_toNat
      rw [inRange_iff Fk.slot_nw, e1, hp0, hl0, toNat_off nB (by
        have := Nat.mul_le_mul_left size hlt.le; omega)] at hG
      omega
  · rw [bytesOf_length]
    rw [show BitVec.ofNat 64 (fieldOf m0.dmem (reg m0 .rdi) 1) = h.ptr from hp0, f2] at hel
    exact hel
  · simp only [List.mem_singleton] at hq
    subst hq
    obtain ⟨i, hi, rfl⟩ := inRange_exists' hV.2.1 hin
    rcases hng _ ho with ho | ho
    · exact hV.2.2.2.1 i hi ho
    · have := hV.1 i hi; rw [Option.isNone_iff_eq_none.mp ho] at this; cases this

/-! ## The `Vec` full: `grow_one` -/

/-- The bytes that were outer memory at the entry: the runtime's, not data memory, or in the old
block. -/
def OldB (σ : RtState) (m0 : MachineData) (old : List Region) (p : BitVec 64) : Prop :=
  σ.own p ∨ (m0.dmem.get? p).isNone ∨ InRegions old p

namespace PF
variable (F : PF size rt S σ h len e m0)
include F

/-- The objects' bytes were not outer memory. -/
theorem obj_not {o : BitVec 64 × Nat} (ho : o ∈ objAddrs (objs size) m0) {i : Nat} (hi : i < o.2) :
    ¬OldB σ m0 (h.block size) (o.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hmap, hnw, -, hown, -⟩ := F.fpre.2.2.1 o ho
  rintro (hx | hx | ⟨r, hr, hin⟩)
  · exact hown i hi hx
  · have := hmap i hi; rw [Option.isNone_iff_eq_none.mp hx] at this; cases this
  · obtain ⟨nr, -, hro⟩ := F.old r hr
    exact not_in_apart nr hnw (hro o ho) hin (inRange_add hnw hi)

/-- The stack's bytes and the return address's were not outer memory. -/
theorem stack_not {i : Nat} (hi : i < S + 8) :
    ¬OldB σ m0 (h.block size) (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i) := by
  have hst := F.fpre.2.1.1
  have h0 := hst.1
  have hnw : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap; rw [rsp_sub h0]; have := hst.2.1; omega
  have ht := toNat_off hnw hi
  obtain ⟨hm, ho⟩ := stack_ok F.fpre (a := rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i)
    (by rw [ht, rsp_sub h0]; omega) (by rw [ht, rsp_sub h0]; omega)
  rintro (hx | hx | ⟨r, hr, hin⟩)
  · exact ho hx
  · rw [Option.isNone_iff_eq_none.mp hx] at hm; cases hm
  · obtain ⟨nr, hrs, -⟩ := F.old r hr
    exact not_in_apart nr hnw hrs hin (inRange_add hnw hi)

end PF

/-- **What the full path's run reaches**, the walk's `PushPost` or a stop entry. -/
abbrev Goal (Stp : MachineState → Prop) (size align : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr) (len : Nat)
    (e : List UInt8) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ PushPost size align rt S σ h len e m0 st.data) ∨
    Stp st

/-! ## The bytes of the run -/

/-- **The walks' first three regions are the run's**: the frame, the `Vec`, the element, which the code only reads. -/
theorem base_in {E : RunCfg} (hE : E.Ok) (hS : 32 ≤ S) (hst : StackOk m0 S) (hI : PushIn E σ S size h len m0) (d : DataMem) {j : Nat} {b : BitVec 64} {n : Nat}
    (hb : [(rspOf m0 - BitVec.ofNat 64 32, 40), (reg m0 .rdi, 24), (reg m0 .rsi, size)][j]? = some (b, n)) {i : Nat} (hi : i < n) :
    E.Rd d (b + BitVec.ofNat 64 i) ∧ (j ≠ 2 → E.Wr d (b + BitVec.ofNat 64 i)) := by
  match j with
  | 0 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb
    have h0 := hst.1
    have h1 := hst.2.1
    have ht : (rspOf m0 - BitVec.ofNat 64 32 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 32 + i := by
      rw [toNat_off (n := 40) (by unfold NoWrap; rw [rsp_sub (by omega)]; omega) hi, rsp_sub (by omega)]
    have := hE.stk d _ (hI.stk (rspOf m0 - BitVec.ofNat 64 32 + BitVec.ofNat 64 i) (by
      unfold scratchRet
      rw [inRange_iff (by rw [rsp_sub h0]; omega), rsp_sub h0, ht]
      omega))
    exact ⟨this.1, fun _ ↦ this.2⟩
  | 1 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb
    have := hI.hdr d _ (ProverAsm.Runtime.inRange_at _ hi)
    exact ⟨this.1, fun _ ↦ this.2⟩
  | 2 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb
    exact ⟨hI.elem d _ (ProverAsm.Runtime.inRange_at _ hi), fun h ↦ absurd rfl h⟩
  | j + 3 => simp at hb

/-- The entry cut's regions are the run's. -/
theorem entry_in {E : RunCfg} (hE : E.Ok) (hS : 32 ≤ S) (hst : StackOk m0 S) (hI : PushIn E σ S size h len m0) :
    (entry size).In (E.Rd m0.dmem) (E.Wr m0.dmem) (g0 32 m0) := by
  intro j b n hb i hi
  have hb' : (envE 0 size m0).regions[j]? = some (b, n) := hb
  rw [entry_regs m0] at hb'
  exact (base_in hE hS hst hI _ hb' hi).imp_right fun h hro ↦ h fun he ↦ hro (by rw [he]; exact List.mem_singleton_self _)

/-- **`slot`'s regions are the run's**: the first three (`hb3`), and the slot, in the live block, which is not frozen. -/
theorem slot_in_run {E : RunCfg} (hE : E.Ok) {off : Sym → Sym} (F : Facts size E.rt S σ e m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 32 (Out σ S 32 m0 []) NoH (slot size off) (Ps size E.rt σ e m0) g st)
    (hb3 : ∀ (j : Nat) (b : BitVec 64) (n : Nat), [(rspOf m0 - BitVec.ofNat 64 32, 40), (reg m0 .rdi, 24), (reg m0 .rsi, size)][j]? = some (b, n) →
      ∀ i < n, E.Rd st.data.dmem (b + BitVec.ofNat 64 i) ∧ (j ≠ 2 → E.Wr st.data.dmem (b + BitVec.ofNat 64 i)))
    (hz : ∀ i < size, ¬ E.Frozen st.data.dmem (slotB size m0 + BitVec.ofNat 64 i)) :
    (slot size off).In (E.Rd st.data.dmem) (E.Wr st.data.dmem) g := by
  obtain ⟨-, hrt, h20, -⟩ := hA.p
  intro j b n hb i hi
  rw [slot_regions, hA.fixed.base_eq, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi, show g 4 = reg m0 .rsi from hA.fixed.regs .rsi, h20] at hb
  rcases Nat.lt_or_ge j 3 with hj | hj
  · have hb' : [(rspOf m0 - BitVec.ofNat 64 32, 40), (reg m0 .rdi, 24), (reg m0 .rsi, size)][j]? = some (b, n) := by
      match j with
      | 0 | 1 | 2 => simpa using hb
      | j + 3 => omega
    exact (hb3 j b n hb' i hi).imp_right fun h hro ↦ h fun he ↦ hro (by rw [he]; exact List.mem_singleton_self _)
  · obtain rfl : j = 3 := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      simp at this
      omega
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb
    have := hE.live _ _ hrt.1 hrt.2.1 _ ⟨_, F.live, F.slot_in (ProverAsm.Runtime.inRange_at _ hi)⟩
    exact ⟨this.1, fun _ ↦ this.2 (hz i hi)⟩

omit [Host] in
/-- A callee's stack below the frame is in the function's. -/
theorem scratchRet_callee {Sg : Nat} (hst : StackOk m0 S) (hS : Sg + 32 ≤ S) {d : MachineData} (hr : rspOf d = rspOf m0 - BitVec.ofNat 64 32)
    {p : BitVec 64} (hp : scratchRet d Sg p) : scratch m0 S p := by
  have h0 := hst.1
  have h1 := hst.2.1
  unfold scratchRet at hp
  unfold scratch
  rw [hr, inRange_iff (by rw [rsp_sub (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]; omega),
    rsp_sub (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)] at hp
  rw [inRange_iff (by rw [rsp_sub h0]; omega), rsp_sub h0]
  omega

/-- **The `Vec` full**: the entry's call of `grow_one`, then, from its return taken as a new entry
memory `m1`, `push_mut_gen`'s slot and return; or a stop entry in `grow_one`. -/
theorem full_run {E : RunCfg} (hE : E.Ok) (hF : E.Full) {c : Copy} (hc : c.Ok) (hg : c.GrowOk) (hp : Placed c.code k) {align Sg : Nat}
    (hgrow : GrowOneE E c.grow c.size align E.rt Sg) (hS : Sg + 32 ≤ S)
    (hpre : PushPre c.size E.rt S σ h len e m0) (hI : PushIn E σ S c.size h len m0) (hfull : len = h.cap.toNat) :
    Eventually E.tr (Goal E.Stp c.size align E.rt S σ h len e m0) ⟨m0, Host.addrOf k⟩ := by
  have F := pf_of hpre
  have hS32 : 32 ≤ S := by omega
  obtain ⟨f0, f1, f2⟩ := fields_of F.hdr
  have hst := F.fpre.2.1.1
  have hV : Mapped m0.dmem (vecA m0) 24 ∧ NoWrap (vecA m0) 24 ∧
      Apart (vecA m0) 24 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      (∀ i < 24, ¬σ.own (vecA m0 + BitVec.ofNat 64 i)) ∧ GotApart (vecA m0) 24 :=
    F.fpre.2.2.1 (vecA m0, 24) List.mem_cons_self
  have hX : Mapped m0.dmem (reg m0 .rsi) c.size ∧ NoWrap (reg m0 .rsi) c.size ∧
      Apart (reg m0 .rsi) c.size (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      (∀ i < c.size, ¬σ.own (reg m0 .rsi + BitVec.ofNat 64 i)) ∧ GotApart (reg m0 .rsi) c.size :=
    F.fpre.2.2.1 (reg m0 .rsi, c.size) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hA := entry_at (k := k) 11 [2] F.fpre F.old hS32
  have hreg : (envE k c.size m0).regions = [(rspOf m0 - BitVec.ofNat 64 32, 40),
      (reg m0 .rdi, 24), (reg m0 .rsi, c.size)] := entry_regs m0
  refine At2.walkE hE hp hA (entry_in hE hS32 hst hI) hc.wE ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨_, hcc, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · -- the `Vec` had room: dead
    exfalso
    have e2 : (envE k c.size m0).load 1 16 8 = BitVec.ofNat 64 (lenN m0) := entry_load m0 2
    have e0 : (envE k c.size m0).load 1 0 8 = BitVec.ofNat 64 (capN m0) := entry_load m0 0
    have hf : cc.eval (envE k c.size m0) = false := by
      simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq]
      change (envE k c.size m0).load 1 16 8 = (envE k c.size m0).load 1 0 8
      rw [e2, e0, lenN, capN, f2, f0, hfull]
    have ht : cc.eval (envE k c.size m0) = true := hcc.1
    rw [hf] at ht
    cases ht
  -- the `Vec` full: the call of `grow_one`
  set V := envE k c.size m0 with hV0
  have hb0 : V.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 32, 40) := by rw [hreg]; rfl
  have hb1 : V.regions[1]? = some (vecA m0, 24) := by rw [hreg]; rfl
  have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 32 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hg.rsp1]
    show V.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = vecA m0 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 1 0) hg.rdi1]
    show V.base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb1]
    exact BitVec.add_zero _
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf hg.w1
  -- the hole: the leaf writes only the frame, data memory at the entry
  have hole1 : HoleKept m0 st1.data := HoleKept.of_sameOutside (R := InLim V [(0, 0, 32)]) hso1
    fun p hp ↦ (inLim_ent F.fpre F.old hS32 hreg (wr := []) rfl hp).1
  have hrt1 : RtAt E.rt σ m0 (h.block c.size) σ st1.data :=
    RtAt.frame (S := S) (fsz := 32)
      ⟨F.fpre.2.1.2.1, F.fpre.2.1.2.2.1, .refl F.fpre.2.1.2.2.2.2.1, fun _ h ↦ .inl h⟩ hso1 hk1
      (fun p hp ↦ inLim_ent F.fpre F.old hS32 hreg (wr := []) rfl hp)
      (inLim_not_got F.fpre hS32 hreg (wr := []) rfl)
  have hv1 : ∀ i < 24, st1.data.dmem.get? (vecA m0 + BitVec.ofNat 64 i) =
      m0.dmem.get? (vecA m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hm.mem 1 _ 24 hb1 i hi]
    unfold memByte
    rw [hg.v1 i hi]
    rfl
  have nV : NoWrap (vecA m0) 24 := hV.2.1
  have h0 := hst.1
  have hnwS : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap; rw [rsp_sub h0]; have := hst.2.1; omega
  -- `grow_one`'s precondition
  have hPc : GrowOnePreFor c.size E.rt Sg σ h st1.data := by
    refine ⟨by call_rule hm.df.trans hA.p, rtpre_callee F.fpre hS (by decide) hrsp1 hk1 hrt1.1 hrt1.2.2.1.1, ?_,
      F.capB, fun b hb ↦ ⟨(F.bl b hb).1, fun i hi ↦ hk1 _ ((F.bl b hb).2.1 i hi), (F.bl b hb).2.2⟩,
      ⟨?_, ?_⟩, fun p ⟨q, hq, hin⟩ ho ↦ ?_, fun l hl i hi hin ↦ hV.2.2.2.2 l hl i hi ?_⟩
    · rw [hrdi1]
      have hd1 : VecHdrAt st1.data.dmem (vecA m0) h len :=
        hdrAt_of (fun i hi ↦ hk1 _ (mapped24 F.hdr i hi)) ((fieldOf_congr hv1 0 (by decide)).trans f0)
          ((fieldOf_congr hv1 1 (by decide)).trans f1) ((fieldOf_congr hv1 2 (by decide)).trans f2)
          F.hdr.2.2.2
      exact ⟨hd1.1, hd1.2.1⟩
    · intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr
      · show NoWrap (reg st1.data .rdi) 16
        rw [hrdi1]; unfold NoWrap at nV ⊢; omega
      · unfold stackRegion NoWrap; rw [hrsp1, rsp_sub (by rw [rsp_sub (by omega)]; omega),
          rsp_sub (by omega)]; have := hst.2.1; omega
      · exact (F.old r hr).1
    · rw [hrdi1]
      simp only [List.pairwise_cons]
      refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, by unfold VecHdr.block; split <;> simp⟩
      · simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · have := F.aVS
          unfold stackRegion Apart at *
          rw [hrsp1, rsp_sub (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
          rw [rsp_sub h0] at this
          omega
        · have : Apart r.1 r.2 (vecA m0) 24 := (F.old r hr).2.2 (vecA m0, 24) List.mem_cons_self
          unfold Apart at *; omega
      · have := (F.old r hr).2.1
        unfold stackRegion Apart at *
        rw [hrsp1, rsp_sub (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
        rw [rsp_sub h0] at this
        omega
    · simp only [List.mem_singleton] at hq
      subst hq
      rw [hrdi1] at hin
      obtain ⟨i, hi, rfl⟩ := inRange_exists' (a := vecA m0) (n := 16)
        (by unfold NoWrap at nV ⊢; omega) hin
      exact hV.2.2.2.1 i (show i < 24 by omega) ho
    · rw [hrdi1] at hin
      exact Nat.lt_of_lt_of_le hin (show (16 : Nat) ≤ 24 by decide)
  -- what `grow_one` takes of the run
  have hfrS : ∀ p, InLim V [(0, 0, 32)] p → scratch m0 S p := fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
    rw [List.mem_singleton] at hq
    subst hq
    rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    rw [rsp_sub (by omega)] at h1 h2
    unfold scratch
    rw [inRange_iff (by rw [rsp_sub h0]; have := hst.2.1; omega), rsp_sub h0]
    omega
  have hGI : GrowIn E σ Sg c.size h st1.data :=
    { stk := fun q hq ↦ hI.stk q (scratchRet_of (scratchRet_callee hst hS hrsp1 hq))
      hdr := fun d q hq ↦ hI.hdr d q (by rw [hrdi1] at hq; exact Nat.lt_of_lt_of_le hq (by decide))
      thaw := hI.thaw.call (hso1.mono fun p hp ↦ .inr (.inl (hfrS p hp))) fun q hq ↦ by
        rcases hq with hq | hq | (hq | hq) | hq
        · exact .inl hq
        · exact .inr (.inl (scratchRet_callee hst hS hrsp1 (scratchRet_of hq)))
        · exact .inr (.inr (.inl (.inl (by rw [hrdi1] at hq; exact Nat.lt_of_lt_of_le hq (by decide)))))
        · exact .inr (.inr (.inl (.inr hq)))
        · exact .inr (.inr (.inr (unm_of_kept hk1 hq)))
      fit := hI.fit.imp_right fun h ↦ h hfull }
  -- the call, to `post` or a stop entry
  set old := h.block c.size with hold
  have hent : ∀ r b n, V.regions[r]? = some (b, n) → ∀ i < n,
      Ent σ S 32 m0 old (b + BitVec.ofNat 64 i) := fun r b n hr ↦
    (regions_ent F.fpre F.old hS32 (entry_regions 32 (objs c.size) 11 [2] m0) hr).2
  have hrc : ∀ p, (σ.own p ∨ scratch st1.data Sg p ∨ InRegions old p ∨
      (st1.data.dmem.get? p).isNone) → Out σ S 32 m0 old p ∨ Unm m0 p := fun p hp ↦ by
    rcases hp with hp | hp | hp | hp
    · exact .inl (.inl hp)
    · exact .inl (scratch_out F.fpre hS hrsp1 hp)
    · exact .inl (.inr (.inr hp))
    · exact .inr (unm_of_kept hk1 hp)
  have hvin : ∀ p, InRange (vecA m0) 16 p → InLim V [(1, 0, 16)] p := fun p hp ↦ by
    rw [inRange_iff (by unfold NoWrap at nV; omega)] at hp
    exact ⟨(1, 0, 16), List.mem_singleton_self _, vecA m0, 24, hb1, by simp; omega, hp.2⟩
  have hinv : ∀ p, InLim V [(1, 0, 16)] p → InRange (vecA m0) 16 p := fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
    rw [List.mem_singleton] at hq
    subst hq
    rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [inRange_iff (by unfold NoWrap at nV; omega)]
    simp only at h1 h2
    omega
  refine Eventually.bindR (At2.callSR (Stp := E.Stp) hA hm hpc (hgrow σ h) ⟨hPc, hGI⟩ (B := post c.size) rfl
    (σ := σP) (res := []) (resM := []) (p := 3) (lim := [(0, 0, 32)]) (clim := [(1, 0, 16)])
    (cp := []) (Rc := fun p ↦ σ.own p ∨ scratch st1.data Sg p ∨ InRegions old p ∨
      (st1.data.dmem.get? p).isNone)
    (H' := fun _ p ↦ InRange (vecA m0) 16 p)
    (P' := fun _ d ↦ GrowOnePostFor c.size align E.rt Sg σ h st1.data d) hg.call ?_) fun st2 h2 ↦ ?_
  · intro st2 hq
    obtain ⟨σ1, h', hrtp, -⟩ := id hq
    rw [hrdi1] at hrtp
    refine ⟨⟨hrtp.2.2.2.1.mono fun p hp ↦ ?_, fun p hp ↦ hrc p hp, fun r b n hr i hi hR ↦ ?_,
      hF.kept hrt1.1 hrtp.2.1 hrtp.2.2.1 (G := InRegions old) (fun _ ⟨r, hr, hin⟩ ↦ ⟨r, (F.bl r hr).1, hin⟩) hrtp.1.2, hrtp.1.1⟩, fun _ hc ↦ (by cases hc), fresh2_none (Nat.le_refl _),
      fun q hq ↦ (by cases hq), fun q hq ↦ (by cases hq), fun p hp ↦ ?_, hq⟩
    · rcases hp with hp | hp | (hp | hp) | hp
      · exact .inr (.inl (.inl hp))
      · exact .inr (.inl (.inr (.inl hp)))
      · exact .inl (hvin p hp)
      · exact .inr (.inl (.inr (.inr (.inl hp))))
      · exact .inr (.inl (.inr (.inr (.inr hp))))
    · have he := hent r b n hr i hi
      rcases hrc _ hR with hR | hR
      · exact he.2 hR
      · have := he.1; unfold Unm at hR; rw [Option.isNone_iff_eq_none.mp hR] at this; cases this
    · rcases hp with hp | hp
      · rcases inLim_append.mp hp with hp | hp
        · exact .inl (covered_all (gC_gok _ _ _ _ _) hg.cov1 hp)
        · exact .inr (.inl (hinv p hp))
      · exact hp.elim
  rcases h2 with hB | hstop
  swap
  · exact .done _ (.inr hstop)
  -- at `post`
  set g2 := gC σP [] [] V st2.data with hg2
  have hq2 : GrowOnePostFor c.size align E.rt Sg σ h st1.data st2.data := hB.p
  obtain ⟨σ1, h', hrtp, hraw', hcap', hlt', hal', hbl', hby', hlive', hmv', hno', -, hdf'⟩ := hq2
  rw [hrdi1] at hrtp hraw' hno'
  replace hcap' : h'.cap.toNat = max (2 * h.cap.toNat) 4 := hcap'
  have hk2 : Kept m0.dmem st2.data.dmem := hB.kept
  have hfx := hB.fixed
  have g17 : g2 17 = rspOf m0 - BitVec.ofNat 64 32 := hfx.base_eq
  have g5 : g2 5 = reg m0 .rdi := hfx.regs .rdi
  have g4 : g2 4 = reg m0 .rsi := hfx.regs .rsi
  have hregP : ((post c.size).envAt k g2 st2.data).regions = [(rspOf m0 - BitVec.ofNat 64 32, 40),
      (reg m0 .rdi, 24), (reg m0 .rsi, c.size)] := by
    show [(g2 17, 40), (g2 5, 24), (g2 4, c.size)] = _
    rw [g17, g5, g4]
  have hfr := (frame_facts F.fpre F.old hS32).2
  simp only [frameRs, objAddrs, objs, List.map_cons, List.map_nil, List.pairwise_cons,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil,
    and_true, IsEmpty.forall_iff, implies_true] at hfr
  obtain ⟨⟨aFV, aFX⟩, -⟩ := hfr
  -- a byte apart from the frame is none of its first 32 bytes
  have notDirty : ∀ {env : Env}, env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 32, 40) →
      ∀ {q : BitVec 64} {n i : Nat}, NoWrap q n → Apart (rspOf m0 - BitVec.ofNat 64 32) 40 q n →
      i < n → ¬InLim env [(0, 0, 32)] (q + BitVec.ofNat 64 i) := by
    intro env he q n i hnw hap hi ⟨qq, hq, b, sz, hb, h1, h2⟩
    rw [List.mem_singleton] at hq
    subst hq
    rw [he, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [toNat_off hnw hi] at h1 h2
    unfold Apart at hap
    simp only at h1 h2
    omega
  have hP0 : ((post c.size).envAt k g2 st2.data).regions[0]? =
      some (rspOf m0 - BitVec.ofNat 64 32, 40) := by rw [hregP]; rfl
  have hframe := hB.frame
  have hsame : ∀ p, Ent σ S 32 m0 (h.block c.size) p →
      ¬InLim ((post c.size).envAt k g2 st2.data) [(0, 0, 32)] p → ¬InRange (vecA m0) 16 p →
      st2.data.dmem.get? p = m0.dmem.get? p := fun p he hd hv ↦
    hframe p fun hx ↦ hx.elim hd fun hx ↦ hx.elim hv fun hx ↦ hx.elim he.2 fun hx ↦ by
      have := he.1; unfold Unm at hx; rw [Option.isNone_iff_eq_none.mp hx] at this; cases this
  have hv2 : ∀ i, 16 ≤ i → i < 24 → st2.data.dmem.get? (vecA m0 + BitVec.ofNat 64 i) =
      m0.dmem.get? (vecA m0 + BitVec.ofNat 64 i) := fun i h16 hi ↦
    hsame _ (hent 1 _ _ hb1 i hi) (notDirty hP0 nV aFV hi) fun hin ↦ by
      unfold InRange at hin
      rw [ProverAsm.Runtime.X64.FinishGrow.add_ofNat_sub, Nat.mod_eq_of_lt (by omega)] at hin
      omega
  have he2 : ∀ i < c.size, st2.data.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) =
      m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) := fun i hi ↦
    hsame _ (hent 2 _ _ (by rw [hreg]; rfl) i hi) (notDirty hP0 hX.2.1 aFX hi)
      (not_in_apart hX.2.1 (by unfold NoWrap at nV ⊢; omega)
        (by have := F.aVX; unfold Apart at this ⊢; omega) (inRange_add hX.2.1 hi))
  have hret2 : ∀ j < 8, st2.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) := fun j hj ↦ by
    have hnw8 : NoWrap (rspOf m0) 8 := hst.2.1
    have ht := toNat_off hnw8 hj
    obtain ⟨hmap, hown⟩ := stack_ok F.fpre (a := rspOf m0 + BitVec.ofNat 64 j) (by omega) (by omega)
    refine hsame _ (ent_of F.fpre hmap hown (by omega) fun r hr hin ↦ ?_) (fun ⟨qq, hq, b, sz, hb, h1, h2⟩ ↦ ?_)
      (not_in_apart (by unfold NoWrap at nV ⊢; omega) hnwS
        (by have := F.aVS; unfold Apart at this ⊢; omega) · ?_)
    · obtain ⟨nr, hrs, -⟩ := F.old r hr
      exact not_in_apart nr hnwS hrs hin (by
        rw [inRange_iff hnwS, ht, rsp_sub h0]; omega)
    · rw [List.mem_singleton] at hq
      subst hq
      rw [hP0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      rw [ht, rsp_sub (by omega)] at h2
      omega
    · rw [inRange_iff hnwS, ht, rsp_sub h0]; omega
  -- what the runtime owns after `grow_one`
  have own1 : ∀ p, σ1.own p → OldB σ m0 (h.block c.size) p := fun p hp ↦ by
    by_cases hv : InRange (vecA m0) 16 p
    · exact absurd hp (hno' p ⟨_, List.mem_singleton_self _, hv⟩)
    rcases hrtp.2.2.2.2.1 p hp with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl (unm_of_kept hk1 h1))
    · rcases h1 with h1 | h1
      · exact absurd h1 hv
      · exact .inr (.inr h1)
  have entNot : ∀ p, Ent σ S 32 m0 (h.block c.size) p → ¬OldB σ m0 (h.block c.size) p :=
    fun p he ho ↦ by
      rcases ho with ho | ho | ho
      · exact he.2 (.inl ho)
      · have := he.1; rw [Option.isNone_iff_eq_none.mp ho] at this; cases this
      · exact he.2 (.inr (.inr ho))
  -- the new block
  have hc0 : h'.cap.toNat ≠ 0 := by rw [hcap']; omega
  have hB' : h'.block c.size = [(h'.ptr, c.size * h'.cap.toNat)] := block_of hc0
  have hnew : (h'.ptr, c.size * h'.cap.toNat) ∈ h'.block c.size := by
    rw [hB']; exact List.mem_cons_self
  have nwN : NoWrap h'.ptr (c.size * h'.cap.toNat) := (hbl' _ hnew).2.2
  have hposN : 0 < c.size * h'.cap.toNat := Nat.mul_pos hc.pos (by omega)
  have newOld : ∀ i < c.size * h'.cap.toNat, OldB σ m0 (h.block c.size) (h'.ptr + BitVec.ofNat 64 i) := by
    rcases hmv' with heq | hh
    · intro i hi
      exact .inr (.inr ⟨(h'.ptr, c.size * h'.cap.toNat), heq ▸ hnew, inRange_add nwN hi⟩)
    · intro i hi
      obtain ⟨h1, -, -⟩ := (hh _ hnew).2.2 i hi
      rcases h1 with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl (unm_of_kept hk1 h1))
      · exact .inr (.inr h1)
  have aNS : Apart h'.ptr (c.size * h'.cap.toNat) (rspOf m0 - BitVec.ofNat 64 S) (S + 8) :=
    apart_of_kind hnwS hposN (by omega) newOld fun i hi ↦ F.stack_not hi
  have aNV : Apart h'.ptr (c.size * h'.cap.toNat) (vecA m0) 24 :=
    apart_of_kind nV hposN (by omega) newOld fun i hi ↦ F.obj_not List.mem_cons_self hi
  have aNX : Apart h'.ptr (c.size * h'.cap.toNat) (reg m0 .rsi) c.size :=
    apart_of_kind hX.2.1 hposN hc.pos newOld fun i hi ↦
      F.obj_not (List.mem_cons_of_mem _ List.mem_cons_self) hi
  -- the `Vec`'s words after `grow_one`
  have hc1 : fieldOf st2.data.dmem (vecA m0) 0 = h'.cap.toNat := by
    show ProverAsm.Runtime.wordOf _ (vecA m0 + 0#64) 8 = _
    rw [BitVec.add_zero]; exact hraw'.1.2
  have hp1 : fieldOf st2.data.dmem (vecA m0) 1 = h'.ptr.toNat := hraw'.2.2
  have hl1 : fieldOf st2.data.dmem (vecA m0) 2 = len := by
    rw [← f2]
    exact wordOf_congr fun i hi ↦ by rw [addr_add]; exact hv2 _ (by omega) (by omega)
  -- the new entry memory
  set m1 : MachineData := { m0 with dmem := st2.data.dmem } with hm1
  have hR : At2 k m1 32 (Out σ1 S 32 m1 []) NoH (post c.size) (fun _ d ↦ d.df = false) g2 st2 :=
    At2.rebase hB rfl hret2 (fun r b n hr i hi ho ↦ by
      have he := hent r b n (by rw [hreg, ← hregP]; exact hr) i hi
      rcases ho with ho | ho | ⟨_, ho, _⟩
      · exact entNot _ he (own1 _ ho)
      · exact he.2 (.inr (.inl ho))
      · cases ho) hdf'.2
  have F1 : Facts c.size E.rt S σ1 e m1 := by
    refine ⟨⟨F.fpre.1, ⟨⟨hst.1, hst.2.1, fun i hi ↦ hk2 _ (hst.2.2 i hi)⟩, hrtp.2.1, hrtp.2.2.1,
      fun p hp ho ↦ ?_, hrtp.got, F.fpre.2.1.2.2.2.2.2⟩, fun o ho ↦ ?_, F.fpre.2.2.2⟩,
      F.len, fun i hi ↦ (he2 i (F.len ▸ hi)).trans (F.bytes i hi), ?_, ?_, ?_, ?_, ?_, ?_, hS32,
      hc.pos⟩
    · obtain ⟨i, hi, rfl⟩ := inRange_exists' hnwS hp
      exact F.stack_not hi (own1 _ ho)
    · obtain ⟨hmap, hnw, hap, hown, hgot⟩ := F.fpre.2.2.1 o ho
      exact ⟨fun i hi ↦ hk2 _ (hmap i hi), hnw, hap, fun i hi hx ↦ F.obj_not ho hi (own1 _ hx), hgot⟩
    · show fieldOf st2.data.dmem (vecA m0) 2 < fieldOf st2.data.dmem (vecA m0) 0
      rw [hl1, hc1, hcap', hfull]; omega
    · show (BitVec.ofNat 64 (fieldOf st2.data.dmem (vecA m0) 1),
        c.size * fieldOf st2.data.dmem (vecA m0) 0) ∈ σ1.live
      rw [hp1, hc1, ofNat_toNat']; exact (hbl' _ hnew).1
    · show (BitVec.ofNat 64 (fieldOf st2.data.dmem (vecA m0) 1)).toNat +
        c.size * fieldOf st2.data.dmem (vecA m0) 0 ≤ 2 ^ 64
      rw [hp1, hc1, ofNat_toNat']; exact nwN
    · show Apart (BitVec.ofNat 64 (fieldOf st2.data.dmem (vecA m0) 1))
        (c.size * fieldOf st2.data.dmem (vecA m0) 0) _ _
      rw [hp1, hc1, ofNat_toNat']; exact aNS
    · show Apart (BitVec.ofNat 64 (fieldOf st2.data.dmem (vecA m0) 1))
        (c.size * fieldOf st2.data.dmem (vecA m0) 0) _ _
      rw [hp1, hc1, ofNat_toNat']; exact aNV
    · show Apart (BitVec.ofNat 64 (fieldOf st2.data.dmem (vecA m0) 1))
        (c.size * fieldOf st2.data.dmem (vecA m0) 0) _ _
      rw [hp1, hc1, ofNat_toNat']; exact aNX
  have hP1 : ptrB m1 = h'.ptr := by
    show BitVec.ofNat 64 (fieldOf st2.data.dmem (vecA m0) 1) = _; rw [hp1, ofNat_toNat']
  have hC1 : capN m1 = h'.cap.toNat := hc1
  have hL1 : lenN m1 = len := hl1
  have hlenP : (sv (σQ c.off) 21).eval ((post c.size).envAt k g2 st2.data) =
      BitVec.ofNat 64 (lenN m1) := by
    show g2 21 = _
    rw [hL1, ← f2]
    exact entry_load m0 2
  -- the two runs' `RtPostRel`s
  have R1 : RtPostRel E.rt S σ σ1 (fun p ↦ InRange (vecA m0) 24 p ∨ InRegions (h.block c.size) p) (InRegions (h.block c.size)) m0 m1 := by
    refine ⟨⟨fun _ _ ↦ rfl, fun p _ ↦ hk2 p⟩, hrtp.2.1, hrtp.2.2.1, hframe.mono fun p hp ↦ ?_,
      fun p hp ↦ ?_, hrtp.got, hrtp.threads⟩
    · rcases hp with ⟨qq, hq, b, sz, hb, h1, h2⟩ | hp | (hp | hp | hp) | hp
      · change qq ∈ [(0, 0, 32)] at hq
        rw [List.mem_singleton] at hq
        subst hq
        rw [hP0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp only at h1 h2
        rw [rsp_sub (by omega)] at h1 h2
        refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [rsp_sub h0]; have := hst.2.1; omega), rsp_sub h0]
        omega
      · exact .inr (.inr (.inl (.inl (Nat.lt_of_lt_of_le hp (by decide)))))
      · exact .inl hp
      · exact .inr (.inl (Nat.lt_of_lt_of_le hp (Nat.sub_le _ _)))
      · exact .inr (.inr (.inl (.inr hp)))
      · exact .inr (.inr (.inr hp))
    · rcases own1 p hp with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inr h1))
  -- a byte of the slot was outer memory at the entry
  have slotOld : ∀ p, InRange (slotB c.size m1) c.size p → OldB σ m0 (h.block c.size) p := fun p hp ↦ by
    have := F1.slot_in hp
    rw [hP1, hC1] at this
    obtain ⟨i, hi, rfl⟩ := inRange_exists' nwN this
    exact newOld i hi
  -- `slot`, the return
  have hSl := to_slot_of hc hg.slot F1 hR rfl hregP hlenP hR.m hR.pc
  have hSin := slot_in_run hE F1 hSl (fun j b n hb i hi ↦ base_in hE hS32 hst hI _ hb hi) fun i hi ↦
    hI.thaw _ R1.2.2.2.1 _ ((slotOld _ (ProverAsm.Runtime.inRange_at _ hi)).elim .inl fun h ↦
      h.elim (fun h ↦ .inr (.inr (.inr h))) fun h ↦ .inr (.inr (.inl (.inr h))))
  refine Eventually.monoR (slot_exit hc hp F1 hSl (hE.run _) hSin)
    fun st' ⟨hpc', hrsp', hq', hole3, hk3⟩ ↦ .inl ⟨by rw [hpc']; exact retOf_congr rfl hret2, hrsp', ?_⟩
  obtain ⟨hdf3, σ2, hR2, hng2, hl2, g0', g1', g2', hel⟩ := hq'
  have R2 := rtPostRel_trans (Gr' := InRegions (h.block c.size)) R1 hR2 hk2 hk3 rfl fun p hp ↦ hp.elim (fun hp ↦ .inr (.inr (.inl hp))) fun hp ↦
    (slotOld p hp).imp_right (·.imp_right .inr)
  -- the hole: the entry's leaf, `grow_one` (its `GrowOnePostFor`), the slot and the return
  have hole' : HoleKept m0 st'.data := fun p hp hn ↦ hole3 p hp (hdf'.1 p hp (hole1 p hp hn))
  have hsl : c.size * len ≤ c.size * h'.cap.toNat := Nat.mul_le_mul_left _ (by rw [hcap', ← hfull]; omega)
  -- the old elements, moved by `grow_one`
  have hby0 : BytesAt st2.data.dmem h'.ptr (NativeRustcX64.bytesOf m0.dmem h.ptr (c.size * len)) := by
    rw [hfull]
    refine (bytesOf_congr fun i hi ↦ ?_) ▸ hby'
    have hc0' : h.cap.toNat ≠ 0 := by intro h0'; rw [h0', Nat.mul_zero] at hi; omega
    have hmo : (h.ptr, c.size * h.cap.toNat) ∈ h.block c.size := by
      rw [block_of hc0']; exact List.mem_cons_self
    obtain ⟨nr, hrs, -⟩ := F.old _ hmo
    replace nr : NoWrap h.ptr (c.size * h.cap.toNat) := nr
    replace hrs : Apart h.ptr (c.size * h.cap.toNat) (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := hrs
    have hap : Apart (rspOf m0 - BitVec.ofNat 64 32) 40 h.ptr (c.size * h.cap.toNat) := by
      unfold Apart at hrs ⊢
      rw [rsp_sub h0] at hrs
      rw [rsp_sub (by omega)]
      omega
    exact hso1 _ (notDirty hb0 nr hap hi)
  have hkeep := live_kept (l := c.size * len) hR2 (hbl' _ hnew).1 hrtp.2.2.1
    ⟨hst.1, hst.2.1, fun i hi ↦ hk2 _ (hst.2.2 i hi)⟩ aNS hsl fun i hi hG ↦ by
      rcases hG with hG | hG
      · exact not_in_apart nwN nV aNV (inRange_add nwN (by omega)) hG
      · change InRange (slotB c.size m1) c.size _ at hG
        have e1 := F1.slot_toNat
        rw [inRange_iff F1.slot_nw, e1, hP1, hL1, toNat_off nwN (by omega)] at hG
        omega
  have hbo := bytesOf_of hby0
  rw [bytesOf_length] at hbo
  rw [hbo] at hkeep
  refine ⟨hdf3, σ2, h', R2,
    hdrAt_of (fun i hi ↦ hk3 _ (hk2 _ (mapped24 F.hdr i hi))) (g0'.trans hc1) (g1'.trans hp1)
      (by rw [g2', hl1]) (by rw [hcap', ← hfull]; omega), hlt',
    fun b hb ↦ ⟨hl2 ▸ (hbl' b hb).1, fun i hi ↦ hk3 _ ((hbl' b hb).2.1 i hi), (hbl' b hb).2.2⟩,
    bytesAt_append' hkeep ?_, .inr ⟨hfull, hcap', hal', hl2.trans hlive', ?_⟩, ?_, ?_, hole'⟩
  · rw [bytesOf_length]
    change BytesAt _ (slotB c.size m1) e at hel
    rwa [slotB, hP1, hL1] at hel
  · rcases hmv' with heq | hh
    · exact .inl heq
    · refine .inr fun b hb ↦ ?_
      rw [hB', List.mem_singleton] at hb
      subst hb
      refine ⟨fun i hi ↦ hk3 _ ((hbl' _ hnew).2.1 i hi), nwN, fun i hi ↦ ⟨?_, fun ho ↦ ?_,
        not_scratchRet hst nwN aNS hi⟩⟩
      · rcases newOld i hi with h1 | h1 | h1
        · exact .inl h1
        · exact .inr (.inl h1)
        · exact .inr (.inr h1)
      · rcases hng2 _ ho with ho | ho
        · exact hrtp.2.2.1.1 _ (hbl' _ hnew).1 i hi ho
        · have := (hbl' _ hnew).2.1 i hi; rw [Option.isNone_iff_eq_none.mp ho] at this; cases this
  · rintro p ⟨q, hq, hin⟩ ho
    rw [List.mem_singleton] at hq
    subst hq
    obtain ⟨i, hi, rfl⟩ := inRange_exists' nV hin
    rcases hng2 _ ho with ho | ho
    · exact F.obj_not List.mem_cons_self hi (own1 _ ho)
    · have := hk2 _ (hV.1 i hi); rw [Option.isNone_iff_eq_none.mp ho] at this; cases this
  · rw [hB']
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact nV
      · exact hnwS
      · exact nwN
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact ⟨⟨F.aVS, apart_symm aNV⟩, apart_symm aNS⟩

/-- **A copy of `push_mut` meets its contract under a run `E`** that loses no byte (a claim's), given its walks' checks, its `grow_one`'s contract and `32` bytes
of stack above `grow_one`'s: with room, `slot_exit` from the entry's leaf; full, `full_run`. -/
theorem push_grow_gen {E : RunCfg} (hE : E.Ok) (hF : E.Full) {c : Copy} (hc : c.Ok) (hg : c.GrowOk) (hp : Placed c.code k) {align Sg : Nat}
    (hgrow : GrowOneE E c.grow c.size align E.rt Sg) (hS : Sg + 32 ≤ S) (σ : RtState) (h : VecHdr) (len : Nat) (e : List UInt8) :
    E.SpecStop (Kraken.label! c.sym) (fun m ↦ PushPre c.size E.rt S σ h len e m ∧ PushIn E σ S c.size h len m) (PushPost c.size align E.rt S σ h len e) := by
  intro m0 ⟨hpre, hI⟩
  have hS32 : 32 ≤ S := by omega
  rw [show Kraken.label! c.sym = Host.addrOf k from hp.label (j := 0) hc.sym]
  have P := pf_of hpre
  obtain ⟨f0, f1, f2⟩ := fields_of P.hdr
  have hle := hpre.2.2.1.2.2.2
  rcases Nat.lt_or_ge len h.cap.toNat with hlt | hge
  swap
  · exact full_run hE hF hc hg hp hgrow hS hpre hI (by omega)
  have F := facts (size := c.size) (room_pre hpre hlt) hS32 hc.pos
  have hst := P.fpre.2.1.1
  have hA := entry_at (k := k) 11 [2] F.fpre (oldOk_nil _ _ _) hS32
  have hreg := entry_regs (k := k) (size := c.size) m0
  refine At2.walkE hE hp hA (entry_in hE hS32 hst hI) hc.wE ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, fun st1 ⟨_, hcc, _⟩ ↦ ?_, trivial⟩
  · have hSl := to_slot_of hc hc.slotFrom F hA rfl (entry_regs m0) (entry_load m0 2) hm hpc
    have hso := hm.sameOutside_within hA.wf hc.wE0
    have hB := block_of (size := c.size) (h := h) (by omega)
    refine Eventually.monoR (slot_exit hc hp F hSl (hE.run _) (slot_in_run hE F hSl (fun j b n hb i hi ↦ base_in hE hS32 hst hI _ hb hi) fun i hi ↦
      hI.thaw _ (hso.mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ .inr (.inl ?_)) _ (.inr (.inr (.inl (.inr ⟨_, by rw [hB]; exact List.mem_cons_self, ?_⟩))))))
      fun st ⟨h1, h2, h3, h4, h5⟩ ↦ .inl ⟨h1, h2, room_post hpre hlt hS32 hc.pos h3 h4 h5⟩
    · rw [List.mem_singleton] at hq
      subst hq
      rw [hreg] at hb
      obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb
      have h0 := hst.1
      simp only at h1 h2
      rw [rsp_sub (by omega)] at h1 h2
      unfold scratch
      rw [inRange_iff (by rw [rsp_sub h0]; have := hst.2.1; omega), rsp_sub h0]
      omega
    · have := F.slot_in (ProverAsm.Runtime.inRange_at (slotB c.size m0) hi)
      rwa [show ptrB m0 = h.ptr by rw [ptrB, f1, ofNat_toNat'], show capN m0 = h.cap.toNat from f0] at this
  · exfalso
    have hf : (cc.eval (envE k c.size m0)) = false := hcc.1
    have e2 : (envE k c.size m0).load 1 16 8 = BitVec.ofNat 64 (lenN m0) := entry_load m0 2
    have e0 : (envE k c.size m0).load 1 0 8 = BitVec.ofNat 64 (capN m0) := entry_load m0 0
    simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at hf
    change (envE k c.size m0).load 1 16 8 = (envE k c.size m0).load 1 0 8 at hf
    rw [e2, e0, show lenN m0 = len from f2, show capN m0 = h.cap.toNat from f0] at hf
    have := congrArg BitVec.toNat hf
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt h.cap.isLt), Nat.mod_eq_of_lt h.cap.isLt] at this
    omega

end

#guard_axioms push_grow_gen

end ProverX64V3Clmul.Shim.Start.PushMut
