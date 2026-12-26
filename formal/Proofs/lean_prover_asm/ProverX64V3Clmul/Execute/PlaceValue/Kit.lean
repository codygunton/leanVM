module

public import Elf.X64.Sym.Cfg.RtKeep
public import ProverX64V3Clmul.Execute.PlaceValue.WalkSet
public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import ProverAsm.Runtime.WriteSafe
public import ProverX64V3Clmul.Runtime.Common
import Elf.X64.Sym.Cfg.RtPost

/-!
# `place_value` (x86-64): the call and its entry facts

A call of `place_value` (`Call`): the runtime, the callees' stack `S`, the runtime's state, the
call's `prior`, lanes and cell, the entry state. As `Prediction::own`'s (`SegRun/Own/Call.lean`):
its outer memory `Out` is the runtime's and the `S` bytes below the frame that `malloc` and
`memcpy` use; `Heapish` the bytes an allocator may hand out; a region the function touches is
`Clean`. `Entry` is `PlaceValueSpec`'s precondition with `S + fsz` bytes of stack.

`RtNow c σ' blocks d`: the runtime at `σ'` in `d`, its memory heapish, the function's live blocks
`blocks` before the caller's, each handed out from the entry; a leaf or a call that writes only
bytes that are none of the runtime's or a GOT slot's (`ByteSafe`) keeps it (`RtNow.keep`).
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (NotOwned InRegions Region)
open ProverX64V3Clmul.Execute.SegWalk (LimbsAt OutOk ReadOk placeValueReads
  placeValueTables)
open ProverAsm.Statement (TablesAt)
open LeanVM LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- A call of `place_value`. -/
structure Call where
  rt : Runtime
  S : Nat
  σ : RtState
  prior : List (K × K)
  lanes : KeccakState
  cc : Fin 8
  m0 : MachineData

namespace Call

/-- The call's stack. -/
abbrev T (c : Call) : Nat := c.S + fsz

/-- The placed cells' count. -/
abbrev n (c : Call) : Nat := nOf c.cc.val

/-- A block's bytes: `16 n`. -/
abbrev blk (c : Call) : Nat := 16 * c.n

/-- The result's address. -/
abbrev out (c : Call) : BitVec 64 := reg c.m0 .rdi

/-- The lanes' address. -/
abbrev lp (c : Call) : BitVec 64 := reg c.m0 .rcx

/-- `prior`'s address. -/
abbrev pp (c : Call) : BitVec 64 := reg c.m0 .rsi

/-- The frame's base, `fsz` below the entry's RSP. -/
abbrev base (c : Call) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 fsz

end Call

/-- The function's outer memory: the runtime's, and the `S` bytes below the frame its callees use. -/
def Out (c : Call) (a : BitVec 64) : Prop :=
  c.σ.own a ∨ InRange (rspOf c.m0 - BitVec.ofNat 64 c.T) c.S a

/-- The bytes an allocator may hand out: the runtime's, or not data memory at the entry. -/
def Heapish (c : Call) (a : BitVec 64) : Prop := c.σ.own a ∨ Unm c.m0 a

/-- A region the function may touch, as it was at the entry: not wrapping, data memory, none of its
bytes outer memory. -/
def Clean (c : Call) (b : BitVec 64) (n : Nat) : Prop :=
  NoWrap b n ∧ Mapped c.m0.dmem b n ∧ ∀ i < n, ¬Out c (b + BitVec.ofNat 64 i)

/-- **The entry's facts**: `PlaceValueSpec`'s precondition with `S + fsz` bytes of stack. -/
structure Entry [Kraken.Labels] (c : Call) : Prop where
  rt : RtPre c.rt c.T c.σ c.m0
  df : c.m0.df = false
  align : (rspOf c.m0).toNat % 16 = 8
  out : OutOk c.σ c.m0 c.T c.out SegWalk.placedBytes
  rdx : (reg c.m0 .rdx).toNat = c.prior.length
  priorAt : LimbsAt c.m0.dmem c.pp c.prior
  lanesAt : ∀ l (hl : l < 25), WordAt c.m0.dmem (c.lp + BitVec.ofNat 64 (8 * l)) 8
    (c.lanes[l]'hl).toNat
  r8 : (reg c.m0 .r8).toNat = 2 * c.cc.val
  len : c.prior.length = c.n
  priorOk : ReadOk c.σ c.m0 c.T c.out (c.pp, 16 * c.prior.length)
  reads : ∀ r ∈ placeValueReads c.lp, ReadOk c.σ c.m0 c.T c.out r ∧ Apart c.out SegWalk.placedBytes r.1 r.2
  tables : TablesAt c.m0 c.T placeValueTables
  align0 : (addrOf ".LCPI195_0").toNat % 32 = 0

/-- The runtime at `σ'` in `d`: its state, its memory heapish, the function's live blocks `blocks`
before the caller's, each handed out from the entry. -/
structure RtNow [Kraken.Labels] (c : Call) (σ' : RtState) (blocks : List (BitVec 64 × Nat))
    (d : MachineData) : Prop where
  at' : RtAt c.rt σ' d.dmem
  own : ∀ p, σ'.own p → Heapish c p
  live : σ'.live = blocks ++ c.σ.live
  handed : ∀ b ∈ blocks, Handed c.T c.σ σ' (fun _ ↦ False) c.m0 d b.1 b.2
  hole : HoleKept c.m0 d
  threads : SameThreads c.σ σ'

end

public section

/-! ## Ranges -/

/-- **Apart by ownership**: bytes the allocator may hand out are none of a clean region's. -/
theorem apart_of_heapish {c : Call} {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : 0 < n2)
    (h : ∀ i < n, Heapish c (b + BitVec.ofNat 64 i)) (hc : Clean c b2 n2) : Apart b n b2 n2 := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  rcases h i hi with h | h
  · exact hc.2.2 j hj (by rw [← hj']; exact .inl h)
  · have h' : c.m0.dmem.get? (b + BitVec.ofNat 64 i) = none := Option.isNone_iff_eq_none.mp h
    have := hc.2.1 j hj
    rw [← hj', h'] at this
    exact absurd this (by decide)

/-- A byte that is not data memory when the function holds its entry's memory (`KeptRel`) is heapish. -/
theorem Heapish.of_none {c : Call} {d : MachineData} {a : BitVec 64}
    (hk : KeptRel (rtRel c.σ.own) c.m0.dmem d.dmem) (h : (d.dmem.get? a).isNone) : Heapish c a :=
  hk.isNoneRt h

/-- A clean region is data memory where the function holds its entry's memory. -/
theorem Clean.mapped_rel {c : Call} {b : BitVec 64} {n : Nat} {d : MachineData} (hc : Clean c b n)
    (hk : KeptRel (rtRel c.σ.own) c.m0.dmem d.dmem) : Mapped d.dmem b n :=
  fun i hi => hk.getRt (fun h => hc.2.2 i hi (.inl h)) (hc.2.1 i hi)

/-- A sub-range of a clean region is clean. -/
theorem Clean.sub {c : Call} {b : BitVec 64} {n o n' : Nat} (h : Clean c b n) (ho : o + n' ≤ n)
    (hn' : 0 < n') : Clean c (b + BitVec.ofNat 64 o) n' := by
  obtain ⟨hnw, hmap, hout⟩ := h
  unfold NoWrap at hnw
  refine ⟨by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega, fun i hi => ?_,
    fun i hi => ?_⟩
  · rw [addr_add]; exact hmap _ (by omega)
  · rw [addr_add]; exact hout _ (by omega)

/-- A heapish byte is in no clean region. -/
theorem heapish_not_clean {c : Call} {a : BitVec 64} (hh : Heapish c a) {b : BitVec 64} {n : Nat}
    (hcl : Clean c b n) {i : Nat} (hi : i < n) : a ≠ b + BitVec.ofNat 64 i := by
  rintro rfl
  rcases hh with h | h
  · exact hcl.2.2 i hi (.inl h)
  · have := hcl.2.1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by decide)

/-- A byte of a clean region is none of the runtime's while its memory is heapish. -/
theorem not_own_clean {c : Call} {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p)
    {b : BitVec 64} {n : Nat} (hc : Clean c b n) {i : Nat} (hi : i < n) :
    ¬σ'.own (b + BitVec.ofNat 64 i) := fun h => heapish_not_clean (hown _ h) hc hi rfl

namespace Entry

variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

theorem rsp_toNat : c.T ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧
    (rspOf c.m0 - BitVec.ofNat 64 c.T).toNat = (rspOf c.m0).toNat - c.T ∧
    c.base.toNat = (rspOf c.m0).toNat - fsz := by
  have h1 := he.rt.1.1
  have h2 := he.rt.1.2.1
  have := (rspOf c.m0).isLt
  have hT : c.T = c.S + fsz := rfl
  have hF : fsz = 192 := rfl
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · show (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat = _
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- The frame is clean: the stack below RSP and the return address, none of the runtime's, above
the callees' stack. -/
theorem frame_clean : Clean c c.base (fsz + 8) := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hT : c.T = c.S + fsz := rfl
  have hF : fsz = 192 := rfl
  have hb : c.base = rspOf c.m0 - BitVec.ofNat 64 c.T + BitVec.ofNat 64 (c.T - fsz) := by
    apply BitVec.eq_of_toNat_eq
    rw [h4, toNat_add_ofNat _ _ (by omega), h3]
    omega
  refine ⟨by unfold NoWrap; omega, fun i hi => ?_, fun i hi h => ?_⟩
  · rw [hb, addr_add]
    exact he.rt.1.2.2 _ (by omega)
  · have hiN : (c.base + BitVec.ofNat 64 i).toNat = c.base.toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    rcases h with h | h
    · refine he.rt.2.2.2.1 _ ?_ h
      unfold scratchRet
      rw [inRange_iff (by omega), hiN, h3]
      omega
    · rw [inRange_iff (by rw [h3]; omega), h3, hiN, h4] at h
      omega

/-- A byte the call reads (`ReadOk`) is not outer memory. -/
theorem not_out_read {r : Region} (hr : ReadOk c.σ c.m0 c.T c.out r) {i : Nat} (hi : i < r.2) :
    ¬Out c (r.1 + BitVec.ofNat 64 i) := fun ho => by
  obtain ⟨-, -, hro⟩ := hr
  obtain ⟨hno, hns, -⟩ := hro i hi
  rcases ho with ho | ho
  · exact hno ho
  · refine hns ?_
    obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
    have hT : c.T = c.S + fsz := rfl
    have hF : fsz = 192 := rfl
    unfold scratchRet
    rw [inRange_iff (by rw [h3]; omega), h3] at ho ⊢
    omega

/-- A range the call reads (`ReadOk`) is clean. -/
theorem clean_read {r : Region} (hr : ReadOk c.σ c.m0 c.T c.out r) : Clean c r.1 r.2 :=
  ⟨hr.2.1, hr.1, fun _ hi => he.not_out_read hr hi⟩

/-- A range the call reads, not empty, is apart from the frame. -/
theorem read_frame {r : Region} (hr : ReadOk c.σ c.m0 c.T c.out r) (hn : 0 < r.2) :
    Apart c.base (fsz + 8) r.1 r.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hT : c.T = c.S + fsz := rfl
  have hF : fsz = 192 := rfl
  refine apart_of_bytes (by omega) hn fun i hi hin => (hr.2.2 i hi).2.1 ?_
  unfold scratchRet
  rw [inRange_iff (by omega), h4] at hin
  rw [inRange_iff (by rw [h3]; omega), h3]
  omega

theorem out_clean : Clean c c.out SegWalk.placedBytes := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hT : c.T = c.S + fsz := rfl
  have hF : fsz = 192 := rfl
  obtain ⟨hmap, hnw, hno, -, hap⟩ := he.out
  refine ⟨hnw, hmap, fun i hi h => ?_⟩
  rcases h with h | h
  · exact hno _ ⟨_, List.mem_singleton_self _, inRange_of_lt _ hi⟩ h
  · unfold NoWrap at hnw
    unfold Apart at hap
    rw [h3] at hap
    rw [inRange_iff (by rw [h3]; omega), h3, toNat_add_ofNat _ _ (by omega)] at h
    omega

theorem out_frame : Apart c.base (fsz + 8) c.out SegWalk.placedBytes := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hT : c.T = c.S + fsz := rfl
  have hF : fsz = 192 := rfl
  have hap := he.out.2.2.2.2
  unfold Apart at hap ⊢
  rw [h3] at hap
  rw [h4]
  omega

/-- A GOT slot of the runtime is clean. -/
theorem got_clean {l : Label} (hl : l ∈ runtimeSyms) : Clean c (gotAddr l) 8 := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hT : c.T = c.S + fsz := rfl
  have hF : fsz = 192 := rfl
  obtain ⟨⟨hmap, -⟩, hnw, hno⟩ := he.rt.2.2.2.2.1.1 l hl
  refine ⟨hnw, hmap, fun i hi h => ?_⟩
  rcases h with h | h
  · exact hno i hi h
  · refine he.rt.2.2.2.2.2 l hl i hi ?_
    unfold scratchRet
    unfold NoWrap at hnw
    rw [inRange_iff (by rw [h3]; omega), h3] at h
    rw [inRange_iff (by rw [h3]; omega), h3]
    omega

/-- A GOT slot is apart from the frame. -/
theorem got_frame {l : Label} (hl : l ∈ runtimeSyms) : Apart c.base (fsz + 8) (gotAddr l) 8 := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hT : c.T = c.S + fsz := rfl
  have hF : fsz = 192 := rfl
  have hnw := (he.rt.2.2.2.2.1.1 l hl).2.1
  unfold NoWrap at hnw
  refine apart_of_bytes (by omega) (by decide) fun i hi hin => he.rt.2.2.2.2.2 l hl i hi ?_
  unfold scratchRet
  rw [inRange_iff (by omega), h4] at hin
  rw [inRange_iff (by rw [h3]; omega), h3]
  omega

/-- A GOT slot is apart from the result. -/
theorem got_out {l : Label} (hl : l ∈ runtimeSyms) : Apart c.out SegWalk.placedBytes (gotAddr l) 8 :=
  apart_of_bytes (by decide) (by decide) fun i hi h => he.out.2.2.2.1 l hl i hi h

/-! ## Calls from the frame's base -/

theorem base_sub : c.base - BitVec.ofNat 64 c.S = rspOf c.m0 - BitVec.ofNat 64 c.T := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hT : c.T = c.S + fsz := rfl
  have hF : fsz = 192 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [h3, BitVec.toNat_sub, BitVec.toNat_ofNat, h4]
  omega

/-- A heapish byte is not on the call's stack or its return address. -/
theorem not_scratchRet_of_heapish {a : BitVec 64} (h : Heapish c a) : ¬scratchRet c.m0 c.T a := by
  intro hs
  rcases h with h | h
  · exact he.rt.2.2.2.1 a hs h
  · obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
    unfold scratchRet at hs
    rw [inRange_iff (by rw [h3]; omega), h3] at hs
    have := he.rt.1.2.2 ((a - (rspOf c.m0 - BitVec.ofNat 64 c.T)).toNat) (by
      rw [BitVec.toNat_sub, h3]; omega)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by decide)

/-- The callee's stack, below the frame's base, is outer memory. -/
theorem scratch_out {d : MachineData} (hd : rspOf d = c.base) {a : BitVec 64}
    (h : scratch d c.S a) : Out c a := by
  unfold scratch at h
  rw [hd, he.base_sub] at h
  exact .inr h

/-- The callee's stack is in the function's stack. -/
theorem scratch_sub {d : MachineData} (hd : rspOf d = c.base) {a : BitVec 64}
    (h : scratchRet d c.S a) : scratchRet c.m0 c.T a := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hT : c.T = c.S + fsz := rfl
  have hF : fsz = 192 := rfl
  unfold scratchRet at h ⊢
  rw [hd, he.base_sub] at h
  rw [inRange_iff (by rw [h3]; omega), h3] at h ⊢
  omega

/-- The callee's stack is safe. -/
theorem safe_scratch {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p) {d : MachineData}
    (hd : rspOf d = c.base) {a : BitVec 64} (h : scratchRet d c.S a) : ByteSafe σ' a := by
  refine ⟨fun ho => he.not_scratchRet_of_heapish (hown a ho) (he.scratch_sub hd h),
    fun ⟨l, hl, i, hi, he'⟩ => he.rt.2.2.2.2.2 l hl i hi ?_⟩
  rw [← he']
  exact he.scratch_sub hd h

/-- The callee's stack is none of the runtime's at the entry. -/
theorem not_own_stack {i : Nat} (hi : i < c.S + 8) :
    ¬c.σ.own (rspOf c.m0 - BitVec.ofNat 64 c.T + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hT : c.T = c.S + fsz := rfl
  have hF : fsz = 192 := rfl
  refine he.rt.2.2.2.1 _ ?_
  unfold scratchRet
  rw [inRange_iff (by rw [h3]; omega), toNat_add_ofNat _ _ (by rw [h3]; omega), h3]
  omega

/-- **The runtime's precondition at a call** from the frame's base. -/
theorem rtPre_call {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' bl d) (hd : rspOf d = c.base) (hk : KeptRel (rtRel c.σ.own) c.m0.dmem d.dmem) :
    RtPre c.rt c.S σ' d := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hT : c.T = c.S + fsz := rfl
  have hF : fsz = 192 := rfl
  refine ⟨⟨?_, ?_, fun i hi => ?_⟩, hrt.at'.1, hrt.at'.2.1,
    fun p hp => (he.safe_scratch hrt.own hd hp).1, hrt.at'.2.2,
    fun l hl i hi h => (he.safe_scratch hrt.own hd h).2 ⟨l, hl, i, hi, rfl⟩⟩
  · rw [hd, h4]; omega
  · rw [hd, h4]; omega
  · rw [hd, he.base_sub]
    exact hk.getRt (he.not_own_stack hi) (he.rt.1.2.2 i (by omega))

/-- A byte of a clean region is not on the callee's stack below the frame. -/
theorem not_scratch_clean {d : MachineData} (hd : rspOf d = c.base) {b : BitVec 64} {n : Nat}
    (hc : Clean c b n) {i : Nat} (hi : i < n) : ¬scratch d c.S (b + BitVec.ofNat 64 i) :=
  fun h => hc.2.2 i hi (he.scratch_out hd h)

/-- The frame's bytes are safe. -/
theorem safe_frame {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p) {i : Nat}
    (hi : i < fsz + 8) : ByteSafe σ' (c.base + BitVec.ofNat 64 i) := by
  refine ⟨not_own_clean hown he.frame_clean hi, fun ⟨l, hl, j, hj, he'⟩ => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hT : c.T = c.S + fsz := rfl
  have hF : fsz = 192 := rfl
  have hnw := (he.rt.2.2.2.2.1.1 l hl).2.1
  unfold NoWrap at hnw
  refine he.rt.2.2.2.2.2 l hl j hj ?_
  rw [← he']
  unfold scratchRet
  rw [inRange_iff (by rw [h3]; omega), h3, toNat_add_ofNat _ _ (by omega), h4]
  omega

/-- The result's bytes are safe. -/
theorem safe_out {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p) {i : Nat}
    (hi : i < SegWalk.placedBytes) : ByteSafe σ' (c.out + BitVec.ofNat 64 i) := by
  refine ⟨not_own_clean hown he.out_clean hi, fun ⟨l, hl, j, hj, he'⟩ => ?_⟩
  refine he.out.2.2.2.1 l hl j hj ?_
  rw [← he']
  exact inRange_of_lt _ hi

end Entry

/-! ## The runtime -/

variable [Kraken.Labels] {c : Call}

/-- **The runtime after writes it allows**: none of the bytes written is the runtime's or a GOT
slot's. -/
theorem RtNow.keep {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d d' : MachineData}
    (h : RtNow c σ' bl d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hR : ∀ a, R a → ByteSafe σ' a)
    (hRm : ∀ a, R a → (d.dmem.get? a).isSome) : RtNow c σ' bl d' := by
  obtain ⟨⟨hinv, ⟨hla1, hla2, hla3⟩, ⟨hg1, hg2⟩⟩, hown, hlive, hhand, hhole, hth⟩ := h
  refine ⟨⟨c.rt.inv_frame σ' _ _ hinv fun p hp => hs p fun hr => (hR p hr).1 hp,
    ⟨hla1, hla2, fun b hb => ⟨mapped_kept hk (hla3 b hb).1, (hla3 b hb).2⟩⟩,
    ⟨fun l hl => ⟨⟨mapped_kept hk (hg1 l hl).1.1, ?_⟩, (hg1 l hl).2⟩, hg2⟩⟩, hown, hlive,
    fun b hb => ⟨mapped_kept hk (hhand b hb).1, (hhand b hb).2⟩,
    hhole.trans (HoleKept.of_sameOutside hs hRm), hth⟩
  rw [← (hg1 l hl).1.2]
  unfold wordOf
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [hs _ fun hr => (hR _ hr).2 ⟨l, hl, i, by simpa using hi, rfl⟩]

omit [Kraken.Labels] in
/-- The bytes of a block handed out from the entry are heapish. -/
theorem heapish_handed {σ' : RtState} {d : MachineData} {b : BitVec 64} {n : Nat}
    (h : Handed c.T c.σ σ' (fun _ ↦ False) c.m0 d b n) : ∀ i < n, Heapish c (b + BitVec.ofNat 64 i) :=
  fun i hi => ((h.2.2 i hi).1).elim .inl fun h => h.elim .inr False.elim

/-- The bytes of a function's block are heapish. -/
theorem RtNow.heapish {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' bl d) {b : BitVec 64 × Nat} (hb : b ∈ bl) :
    ∀ i < b.2, Heapish c (b.1 + BitVec.ofNat 64 i) :=
  heapish_handed (hrt.handed b hb)

/-- The bytes of a function's block are safe. -/
theorem RtNow.safe {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' bl d) {b : BitVec 64 × Nat} (hb : b ∈ bl) {i : Nat} (hi : i < b.2) :
    ByteSafe σ' (b.1 + BitVec.ofNat 64 i) :=
  safe_live hrt.at' (by rw [hrt.live]; exact List.mem_append_left _ hb) hi

/-- A byte in a range of a function's block is heapish. -/
theorem RtNow.heapish_in {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' bl d) {q : BitVec 64 × Nat} (hq : q ∈ bl) {a : BitVec 64}
    (h : InRange q.1 q.2 a) : Heapish c a := by
  have hnw := (hrt.handed q hq).2.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
  exact hrt.heapish hq i hi

/-- A byte in a range of a function's block is safe. -/
theorem RtNow.safe_in {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' bl d) {q : BitVec 64 × Nat} (hq : q ∈ bl) {a : BitVec 64}
    (h : InRange q.1 q.2 a) : ByteSafe σ' a := by
  have hnw := (hrt.handed q hq).2.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
  exact hrt.safe hq hi

/-- **The runtime after no new block**: the live blocks unchanged. -/
theorem RtNow.same {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (hrt : RtNow c σ' bl d1) (hk : KeptRel (rtRel c.σ.own) c.m0.dmem d1.dmem)
    {S : Nat} {G : BitVec 64 → Prop} (hG : ∀ a, G a → Heapish c a)
    (hpost : RtPost c.rt S σ' σ'' G d1 d2) (hlive : σ''.live = σ'.live) (hhk : HoleKept d1 d2) :
    RtNow c σ'' bl d2 := by
  have hown : ∀ q, σ''.own q → Heapish c q := fun q hq => by
    rcases hpost.owns q hq with h | h | h
    · exact hrt.own q h
    · exact Heapish.of_none hk h
    · exact hG q h
  refine ⟨hpost.rtAt, hown, by rw [hlive, hrt.live], fun b hb => ?_,
    hrt.hole.trans hhk, hrt.threads.trans hpost.threads⟩
  obtain ⟨-, h2, h3⟩ := hrt.handed b hb
  have hbl : b ∈ σ''.live := by rw [hlive, hrt.live]; exact List.mem_append_left _ hb
  exact ⟨(hpost.apart.2.2 b hbl).1, h2, fun i hi => ⟨(h3 i hi).1, hpost.apart.1 b hbl i hi,
    (h3 i hi).2.2⟩⟩

/-- **After an allocation**: `malloc` from `d1` handed out `p`, `n` bytes, and took the runtime
from `σ'` to `σ''`; `RtNow` with the block live. -/
theorem RtNow.alloc (he : Entry c) {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (hrt : RtNow c σ' bl d1)
    (hk : KeptRel (rtRel c.σ.own) c.m0.dmem d1.dmem)
    (hpost : RtPost c.rt c.S σ' σ'' (fun _ ↦ False) d1 d2)
    {p : BitVec 64} {n : Nat} (hH : Handed c.S σ' σ'' (fun _ ↦ False) d1 d2 p n)
    (hlive : σ''.live = (p, n) :: σ'.live) (hhk : HoleKept d1 d2) :
    RtNow c σ'' ((p, n) :: bl) d2 := by
  have hown : ∀ q, σ''.own q → Heapish c q := fun q hq => by
    rcases hpost.owns q hq with h | h | h
    · exact hrt.own q h
    · exact Heapish.of_none hk h
    · exact h.elim
  refine ⟨hpost.rtAt, hown, by rw [hlive, hrt.live]; rfl,
    fun b hb => ?_, hrt.hole.trans hhk, hrt.threads.trans hpost.threads⟩
  simp only [List.mem_cons] at hb
  rcases hb with rfl | hb
  · refine ⟨hH.1, hH.2.1, fun i hi => ?_⟩
    obtain ⟨ho, hno, -⟩ := hH.2.2 i hi
    have hh : Heapish c (p + BitVec.ofNat 64 i) := by
      rcases ho with h | h | h
      · exact hrt.own _ h
      · exact Heapish.of_none hk h
      · exact h.elim
    exact ⟨hh.elim .inl fun h => .inr (.inl h), hno, he.not_scratchRet_of_heapish hh⟩
  · obtain ⟨-, h2, h3⟩ := hrt.handed b hb
    have hbl : b ∈ σ''.live := by
      rw [hlive, hrt.live]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hb)
    exact ⟨(hpost.apart.2.2 b hbl).1, h2, fun i hi => ⟨(h3 i hi).1, hpost.apart.1 b hbl i hi,
      (h3 i hi).2.2⟩⟩

/-- **The runtime after `free`** of the function's block `q`. -/
theorem RtNow.free {σ' σ'' : RtState} {q : BitVec 64 × Nat} {bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} {S : Nat} (hrt : RtNow c σ' (q :: bl) d1)
    (hk : KeptRel (rtRel c.σ.own) c.m0.dmem d1.dmem)
    (hpost : RtPostFree c.rt S σ' σ'' (InRange q.1 q.2) d1 d2) (hlive : σ''.live = σ'.live.erase q)
    (hhk : HoleKept d1 d2) : RtNow c σ'' bl d2 := by
  have hl : σ''.live = bl ++ c.σ.live := by
    rw [hlive, hrt.live, List.cons_append, List.erase_cons_head]
  refine ⟨hpost.rtAt, fun p hp => ?_, hl,
    fun b hb => ?_, hrt.hole.trans hhk, hrt.threads.trans hpost.threads⟩
  · rcases hpost.owns p hp with h | h | h
    · exact hrt.own p h
    · exact Heapish.of_none hk h
    · exact hrt.heapish_in (List.mem_cons_self ..) h
  · obtain ⟨-, h2, h3⟩ := hrt.handed b (List.mem_cons_of_mem _ hb)
    have hbl : b ∈ σ''.live := by rw [hl]; exact List.mem_append_left _ hb
    exact ⟨hpost.apart.2.2 b hbl |>.1, h2, fun i hi => ⟨(h3 i hi).1,
      hpost.apart.1 b hbl i hi, (h3 i hi).2.2⟩⟩

/-- The footprint of a call into the runtime at `σ'` from `d1`. -/
@[expose] def rtFoot (c : Call) (σ' : RtState) (d1 : MachineData) (G : BitVec 64 → Prop)
    (a : BitVec 64) : Prop :=
  σ'.own a ∨ scratch d1 c.S a ∨ G a ∨ (d1.dmem.get? a).isNone

/-- **A call into the runtime is a `CallEff`**: from `d1` (RSP the frame's base, `RtNow`), its
memory changed only in the runtime's, the callee's stack, `G` (heapish) and the bytes that were not
data memory; the caller's regions mapped and none of their bytes the runtime's, on the callee's
stack or in `G`. -/
theorem callEff_rt (he : Entry c) {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (hrt : RtNow c σ' bl d1) (hd : rspOf d1 = c.base)
    (hk0 : KeptRel (rtRel c.σ.own) c.m0.dmem d1.dmem) {G : BitVec 64 → Prop}
    (hG : ∀ a, G a → Heapish c a) (hpost : RtPost c.rt c.S σ' σ'' G d1 d2)
    {E : Env} {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬σ'.own (b + BitVec.ofNat 64 i) ∧ ¬scratch d1 c.S (b + BitVec.ofNat 64 i) ∧
        ¬G (b + BitVec.ofNat 64 i)) :
    CallEff E (Out c) c.m0 B g' p clim (rtFoot c σ' d1 G) d1 d2 (rtRel c.σ.own) :=
  CallEff.of_rt hpost hk0 (fun a h => hrt.own a h) (fun a h => .inl (.inl h))
    (fun a h => .inl (he.scratch_out hd h))
    (fun a h => (hG a h).elim (fun h => .inl (.inl h)) .inr) hmapped
    fun r b n hr i hi h => by
      obtain ⟨h1, h2, h3⟩ := happ r b n hr i hi
      rcases h with h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h

end

end ProverX64V3Clmul.Execute.PlaceValue
