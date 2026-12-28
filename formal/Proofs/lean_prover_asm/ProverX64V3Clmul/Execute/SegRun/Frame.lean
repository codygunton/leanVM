module

public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import ProverX64V3Clmul.Execute.SegRun.WriteSafe
public import ProverAsm.Runtime.Hole
public import ProverX64V3Clmul.Runtime.Common
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# A function's frame and the runtime, for its cut proof (x86-64)

A function with a frame of `F` bytes below its entry's RSP (its pushes, its locals and the return
slot of its calls), which calls into the runtime with RSP at the frame's base, `S` bytes of stack
below it for the callees (`Fr`). `Fr.Ok`: the runtime's precondition at the entry with `S + F` bytes.

Its outer memory `Out` is the runtime's and the `S` bytes below the frame; `Heapish` the bytes an
allocator may hand out. A region the function reads or writes is `Clean`: not wrapping, data memory,
none of its bytes outer memory. `Area` is a read-only area of a precondition, as `OwnArea`
states one.

`RtNow f σ' blocks d`: the runtime at `σ'` in `d`, its memory heapish, its live blocks the
function's `blocks` and the caller's, each of `blocks` handed out from the entry. A leaf or a call that writes only
bytes that are none of the runtime's or a GOT slot's (`ByteSafe`) keeps it (`RtNow.keep`). A call into
the runtime from the frame's base is a `CallEff` (`callEff_rt`).

This is `Prediction::own`'s `Own.Call` with the frame's size and the entry's facts abstracted.
-/

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- A function's frame: the runtime, the callees' stack `S`, the frame's size `F`, the runtime's
state and the machine at the entry. -/
structure Fr where
  rt : Runtime
  S : Nat
  F : Nat
  σ : RtState
  m0 : MachineData

namespace Fr

/-- The frame's base, `F` bytes below the entry's RSP. -/
abbrev base (f : Fr) : BitVec 64 := rspOf f.m0 - BitVec.ofNat 64 f.F

/-- The function's outer memory: the runtime's, and the `S` bytes below the frame. -/
def Out (f : Fr) (a : BitVec 64) : Prop :=
  f.σ.own a ∨ InRange (rspOf f.m0 - BitVec.ofNat 64 (f.S + f.F)) f.S a

/-- The bytes an allocator may hand out: the runtime's, or not data memory at the entry. -/
def Heapish (f : Fr) (a : BitVec 64) : Prop := f.σ.own a ∨ Unm f.m0 a

/-- A region the function may touch: not wrapping, data memory, none of its bytes outer memory. -/
def Clean (f : Fr) (b : BitVec 64) (n : Nat) : Prop :=
  NoWrap b n ∧ Mapped f.m0.dmem b n ∧ ∀ i < n, ¬f.Out (b + BitVec.ofNat 64 i)

/-- `n` bytes at `a` the function reads: data memory, not wrapping, apart from the stack (`S + F`
bytes below RSP and the return address) and none of them the runtime's. -/
def Area (f : Fr) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped f.m0.dmem a n ∧ NoWrap a n ∧
    Apart (rspOf f.m0 - BitVec.ofNat 64 (f.S + f.F)) (f.S + f.F + 8) a n ∧
    ∀ i < n, ¬f.σ.own (a + BitVec.ofNat 64 i)

/-- What the function may have released, for the cuts: the runtime's memory at the entry. A block that it was handed and
gave back comes from that memory, or was no data memory at the entry. -/
abbrev rel (f : Fr) : Option (BitVec 64 → Prop) := rtRel f.σ.own

/-- The data memory of the entry stays mapped, but the runtime's (the C library may unmap pages of its own). -/
abbrev Keeps (f : Fr) (d : MachineData) : Prop := KeptRel f.rel f.m0.dmem d.dmem

/-- The entry's facts: the runtime's precondition with `S + F` bytes. -/
abbrev Ok [Kraken.Labels] (f : Fr) : Prop := RtPre f.rt (f.S + f.F) f.σ f.m0

/-- The runtime at `σ'` in `d`: its state, its memory heapish, its live blocks the function's
`blocks` and the caller's, each of `blocks` handed out from the entry; the hole left alone since
the entry (`HoleKept`: the function's writes are to data memory, its runtime calls' posts keep it). -/
structure RtNow [Kraken.Labels] (f : Fr) (σ' : RtState) (blocks : List (BitVec 64 × Nat))
    (d : MachineData) : Prop where
  at' : RtAt f.rt σ' d.dmem
  own : ∀ p, σ'.own p → f.Heapish p
  live : ∀ b, b ∈ σ'.live ↔ b ∈ blocks ∨ b ∈ f.σ.live
  handed : ∀ b ∈ blocks, Handed (f.S + f.F) f.σ σ' (fun _ ↦ False) f.m0 d b.1 b.2
  hole : HoleKept f.m0 d
  threads : SameThreads f.σ σ'

/-- The footprint of a call into the runtime at `σ'` from `d1`. -/
def rtFoot (f : Fr) (σ' : RtState) (d1 : MachineData) (G : BitVec 64 → Prop) (a : BitVec 64) :
    Prop :=
  σ'.own a ∨ scratch d1 f.S a ∨ G a ∨ (d1.dmem.get? a).isNone

end Fr

end

public section

/-- A byte of a range is its base plus an offset below its length. -/
theorem inRange_addr {b q : BitVec 64} {n : Nat} (h : InRange b n q) :
    ∃ i < n, q = b + BitVec.ofNat 64 i :=
  ⟨(q - b).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

namespace Fr

variable {f : Fr}

/-! ## Ranges -/

/-- **Apart by ownership**: bytes the allocator may hand out are none of a clean region's. -/
theorem apart_of_heapish {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : 0 < n2)
    (h : ∀ i < n, f.Heapish (b + BitVec.ofNat 64 i)) (hc : f.Clean b2 n2) : Apart b n b2 n2 := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  rcases h i hi with h | h
  · exact hc.2.2 j hj (by rw [← hj']; exact .inl h)
  · have h' : f.m0.dmem.get? (b + BitVec.ofNat 64 i) = none := Option.isNone_iff_eq_none.mp h
    have := hc.2.1 j hj
    rw [← hj', h'] at this
    exact absurd this (by decide)

/-- A sub-range of a clean region is clean. -/
theorem Clean.sub {b : BitVec 64} {n o n' : Nat} (h : f.Clean b n) (ho : o + n' ≤ n)
    (hn' : 0 < n') : f.Clean (b + BitVec.ofNat 64 o) n' := by
  obtain ⟨hnw, hmap, hout⟩ := h
  unfold NoWrap at hnw
  refine ⟨by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega, fun i hi => ?_,
    fun i hi => ?_⟩
  · rw [addr_add]; exact hmap _ (by omega)
  · rw [addr_add]; exact hout _ (by omega)

/-- A clean region stays mapped. -/
theorem Clean.mapped {b : BitVec 64} {n : Nat} (hc : f.Clean b n) {d : MachineData} (hk : f.Keeps d) :
    Mapped d.dmem b n := fun i hi => hk.getRt (fun h => hc.2.2 i hi (.inl h)) (hc.2.1 i hi)

/-- An area stays mapped. -/
theorem Area.mapped {a : BitVec 64} {n : Nat} (hc : f.Area a n) {d : MachineData} (hk : f.Keeps d) :
    Mapped d.dmem a n := fun i hi => hk.getRt (hc.2.2.2 i hi) (hc.1 i hi)

/-- What is not data memory after a run is heapish. -/
theorem Keeps.heapish {d : MachineData} (hk : f.Keeps d) {a : BitVec 64} (h : (d.dmem.get? a).isNone) : f.Heapish a :=
  hk.isNoneRt h

/-- A heapish byte is in no clean region. -/
theorem heapish_not_clean {a : BitVec 64} (hh : f.Heapish a) {b : BitVec 64} {n : Nat}
    (hcl : f.Clean b n) {i : Nat} (hi : i < n) : a ≠ b + BitVec.ofNat 64 i := by
  rintro rfl
  rcases hh with h | h
  · exact hcl.2.2 i hi (.inl h)
  · have := hcl.2.1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by decide)

/-- A byte of a clean region is none of the runtime's while its memory is heapish. -/
theorem not_own_clean {σ' : RtState} (hown : ∀ p, σ'.own p → f.Heapish p) {b : BitVec 64}
    {n : Nat} (hc : f.Clean b n) {i : Nat} (hi : i < n) : ¬σ'.own (b + BitVec.ofNat 64 i) :=
  fun h => heapish_not_clean (hown _ h) hc hi rfl

/-- **A region off the stack and the runtime's memory is clean**: not wrapping, each byte data
memory, none of the runtime's, none on the function's stack. -/
theorem clean_of_bytes {b : BitVec 64} {n : Nat} (hnw : NoWrap b n)
    (h : ∀ i < n, (f.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧
      ¬f.σ.own (b + BitVec.ofNat 64 i) ∧ ¬scratchRet f.m0 (f.S + f.F) (b + BitVec.ofNat 64 i)) :
    f.Clean b n := by
  refine ⟨hnw, fun i hi => (h i hi).1, fun i hi ho => ?_⟩
  rcases ho with ho | ho
  · exact (h i hi).2.1 ho
  · refine (h i hi).2.2 ?_
    unfold scratchRet
    unfold InRange at ho ⊢
    omega

namespace Ok

variable [Kraken.Labels] (he : f.Ok)
include he

theorem rsp_toNat : (f.S + f.F) ≤ (rspOf f.m0).toNat ∧ (rspOf f.m0).toNat + 8 ≤ 2 ^ 64 ∧
    (rspOf f.m0 - BitVec.ofNat 64 (f.S + f.F)).toNat = (rspOf f.m0).toNat - (f.S + f.F) ∧
    f.base.toNat = (rspOf f.m0).toNat - f.F := by
  have h1 := he.1.1
  have h2 := he.1.2.1
  have := (rspOf f.m0).isLt
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · simp only [Fr.base]; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- The frame is clean: the stack below RSP and the return address, none of the runtime's, above
the callees' stack. -/
theorem frame_clean : f.Clean f.base (f.F + 8) := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hb : f.base = rspOf f.m0 - BitVec.ofNat 64 (f.S + f.F) + BitVec.ofNat 64 f.S := by
    apply BitVec.eq_of_toNat_eq
    rw [h4, toNat_add_ofNat _ _ (by omega), h3]
    omega
  refine ⟨by unfold NoWrap; omega, fun i hi => ?_, fun i hi h => ?_⟩
  · rw [hb, addr_add]
    exact he.1.2.2 _ (by omega)
  · have hiN : (f.base + BitVec.ofNat 64 i).toNat = f.base.toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    rcases h with h | h
    · refine he.2.2.2.1 _ ?_ h
      unfold scratchRet
      rw [inRange_iff (by omega), hiN, h3]
      omega
    · rw [inRange_iff (by rw [h3]; omega), h3, hiN, h4] at h
      omega

/-- A read-only area is clean. -/
theorem clean_of_area {b : BitVec 64} {n : Nat} (ha : f.Area b n) : f.Clean b n := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  obtain ⟨hmap, hnw, hap, hno⟩ := ha
  refine ⟨hnw, hmap, fun i hi h => ?_⟩
  rcases h with h | h
  · exact hno i hi h
  · unfold NoWrap at hnw
    unfold Apart at hap
    rw [h3] at hap
    rw [inRange_iff (by rw [h3]; omega), h3, toNat_add_ofNat _ _ (by omega)] at h
    omega

/-- A read-only area is apart from the frame. -/
theorem area_frame {b : BitVec 64} {n : Nat} (ha : f.Area b n) : Apart f.base (f.F + 8) b n := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hap := ha.2.2.1
  unfold Apart at hap ⊢
  rw [h3] at hap
  rw [h4]
  omega

/-- A GOT slot of the runtime is clean. -/
theorem got_clean {l : Label} (hl : l ∈ runtimeSyms) : f.Clean (gotAddr l) 8 := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  obtain ⟨⟨hmap, -⟩, hnw, hno⟩ := he.2.2.2.2.1.1 l hl
  refine ⟨hnw, hmap, fun i hi h => ?_⟩
  rcases h with h | h
  · exact hno i hi h
  · refine he.2.2.2.2.2 l hl i hi ?_
    unfold scratchRet
    unfold NoWrap at hnw
    rw [inRange_iff (by rw [h3]; omega), h3] at h
    rw [inRange_iff (by rw [h3]; omega), h3]
    omega

/-- A byte of the frame is on the function's stack. -/
theorem frame_scratch {a : BitVec 64} (h : InRange f.base (f.F + 8) a) :
    scratchRet f.m0 (f.S + f.F) a := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  rw [inRange_iff (by omega), h4] at h
  unfold scratchRet
  rw [inRange_iff (by rw [h3]; omega), h3]
  omega

/-- A region off the function's stack is apart from the frame. -/
theorem apart_frame {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : ∀ i < n, ¬scratchRet f.m0 (f.S + f.F) (b + BitVec.ofNat 64 i)) :
    Apart f.base (f.F + 8) b n :=
  apart_of_bytes (by omega) hn fun i hi hr => h i hi (he.frame_scratch hr)

/-- A GOT slot of the runtime is apart from the frame. -/
theorem frame_got {l : Label} (hl : l ∈ runtimeSyms) : Apart f.base (f.F + 8) (gotAddr l) 8 :=
  he.apart_frame (by decide) fun i hi => he.2.2.2.2.2 l hl i hi

/-! ## Calls from the frame's base -/

theorem base_sub : f.base - BitVec.ofNat 64 f.S = rspOf f.m0 - BitVec.ofNat 64 (f.S + f.F) := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  apply BitVec.eq_of_toNat_eq
  rw [h3, BitVec.toNat_sub, BitVec.toNat_ofNat, h4]
  omega

/-- A heapish byte is not on the call's stack or its return address. -/
theorem not_scratchRet_of_heapish {a : BitVec 64} (h : f.Heapish a) :
    ¬scratchRet f.m0 (f.S + f.F) a := by
  intro hs
  rcases h with h | h
  · exact he.2.2.2.1 a hs h
  · obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
    unfold scratchRet at hs
    rw [inRange_iff (by rw [h3]; omega), h3] at hs
    have := he.1.2.2 ((a - (rspOf f.m0 - BitVec.ofNat 64 (f.S + f.F))).toNat) (by
      rw [BitVec.toNat_sub, h3]; omega)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by decide)

/-- The callee's stack, below the frame's base, is outer memory. -/
theorem scratch_out {d : MachineData} (hd : rspOf d = f.base) {a : BitVec 64}
    (h : scratch d f.S a) : f.Out a := by
  unfold scratch at h
  rw [hd, he.base_sub] at h
  exact .inr h

/-- The callee's stack is in the function's stack. -/
theorem scratch_sub {d : MachineData} (hd : rspOf d = f.base) {a : BitVec 64}
    (h : scratchRet d f.S a) : scratchRet f.m0 (f.S + f.F) a := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  unfold scratchRet at h ⊢
  rw [hd, he.base_sub] at h
  rw [inRange_iff (by rw [h3]; omega), h3] at h ⊢
  omega

/-- The callee's stack is safe. -/
theorem safe_scratch {σ' : RtState} (hown : ∀ p, σ'.own p → f.Heapish p) {d : MachineData}
    (hd : rspOf d = f.base) {a : BitVec 64} (h : scratchRet d f.S a) : ByteSafe σ' a := by
  refine ⟨fun ho => he.not_scratchRet_of_heapish (hown a ho) (he.scratch_sub hd h),
    fun ⟨l, hl, i, hi, he'⟩ => he.2.2.2.2.2 l hl i hi ?_⟩
  rw [← he']
  exact he.scratch_sub hd h

/-- **The runtime's precondition at a call** from the frame's base. -/
theorem rtPre_call {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : f.RtNow σ' bl d) (hd : rspOf d = f.base) (hk : f.Keeps d) :
    RtPre f.rt f.S σ' d := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  refine ⟨⟨?_, ?_, fun i hi => ?_⟩, hrt.at'.1, hrt.at'.2.1,
    fun p hp => (he.safe_scratch hrt.own hd hp).1, hrt.at'.2.2,
    fun l hl i hi h => (he.safe_scratch hrt.own hd h).2 ⟨l, hl, i, hi, rfl⟩⟩
  · rw [hd, h4]; omega
  · rw [hd, h4]; omega
  · rw [hd, he.base_sub]
    exact hk.getRt (he.2.2.2.1 _ (inRange_of_lt _ (n := f.S + f.F + 8) (by omega))) (he.1.2.2 i (by omega))

/-- A byte of a clean region is not on the callee's stack below the frame. -/
theorem not_scratch_clean {d : MachineData} (hd : rspOf d = f.base) {b : BitVec 64} {n : Nat}
    (hc : f.Clean b n) {i : Nat} (hi : i < n) : ¬scratch d f.S (b + BitVec.ofNat 64 i) :=
  fun h => hc.2.2 i hi (he.scratch_out hd h)

/-- The frame's bytes are safe. -/
theorem safe_frame {σ' : RtState} (hown : ∀ p, σ'.own p → f.Heapish p) {i : Nat}
    (hi : i < f.F + 8) : ByteSafe σ' (f.base + BitVec.ofNat 64 i) := by
  refine ⟨not_own_clean hown he.frame_clean hi, fun ⟨l, hl, j, hj, he'⟩ => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hnw := (he.2.2.2.2.1.1 l hl).2.1
  unfold NoWrap at hnw
  refine he.2.2.2.2.2 l hl j hj ?_
  rw [← he']
  unfold scratchRet
  rw [inRange_iff (by rw [h3]; omega), h3, toNat_add_ofNat _ _ (by omega), h4]
  omega

/-- The runtime at the entry. -/
theorem rtNow : f.RtNow f.σ [] f.m0 :=
  ⟨⟨he.2.1, he.2.2.1, he.2.2.2.2.1⟩, fun _ h => .inl h, fun _ => by simp, (fun _ h => nomatch h),
    HoleKept.refl _, rfl, rfl⟩

/-- A byte of the entry's stack (the callees', the frame's and the return address) is data memory
in memory that keeps the entry's data memory (`StackOk`). -/
theorem mapped_scratchRet {d : MachineData} (hk : f.Keeps d) {a : BitVec 64}
    (h : scratchRet f.m0 (f.S + f.F) a) : (d.dmem.get? a).isSome :=
  hk.getRt (he.2.2.2.1 a h) (he.1.2.2.isSome_of_inRange h)

end Ok

/-! ## The runtime -/

variable [Kraken.Labels]

/-- **The runtime after writes it allows**: none of the bytes written is the runtime's or a GOT
slot's, each data memory (so the hole stays as it was). -/
theorem RtNow.keep {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d d' : MachineData}
    (h : f.RtNow σ' bl d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hR : ∀ a, R a → ByteSafe σ' a)
    (hRm : ∀ a, R a → (d.dmem.get? a).isSome) : f.RtNow σ' bl d' := by
  obtain ⟨⟨hinv, ⟨hla1, hla2, hla3⟩, ⟨hg1, hg2⟩⟩, hown, hlive, hhand, hhole, hth⟩ := h
  refine ⟨⟨f.rt.inv_frame σ' _ _ hinv fun p hp => hs p fun hr => (hR p hr).1 hp,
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
    (h : Handed (f.S + f.F) f.σ σ' (fun _ ↦ False) f.m0 d b n) :
    ∀ i < n, f.Heapish (b + BitVec.ofNat 64 i) :=
  fun i hi => ((h.2.2 i hi).1).elim .inl fun h => h.elim .inr False.elim

/-- The bytes of a function's block are heapish. -/
theorem RtNow.heapish {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : f.RtNow σ' bl d) {b : BitVec 64 × Nat} (hb : b ∈ bl) :
    ∀ i < b.2, f.Heapish (b.1 + BitVec.ofNat 64 i) :=
  heapish_handed (hrt.handed b hb)

/-- A byte of a function's block is data memory. -/
theorem RtNow.mapped {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : f.RtNow σ' bl d) {b : BitVec 64 × Nat} (hb : b ∈ bl) {a : BitVec 64}
    (h : InRange b.1 b.2 a) : (d.dmem.get? a).isSome :=
  (hrt.handed b hb).1.isSome_of_inRange h

/-- The bytes of a function's block are safe. -/
theorem RtNow.safe {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : f.RtNow σ' bl d) {b : BitVec 64 × Nat} (hb : b ∈ bl) {i : Nat} (hi : i < b.2) :
    ByteSafe σ' (b.1 + BitVec.ofNat 64 i) :=
  safe_live hrt.at' ((hrt.live _).mpr (.inl hb)) hi

/-- **The runtime after no new block**, a call given `G` that leaves the runtime owning no byte it
did not own but unmapped ones: the same live blocks. -/
theorem RtNow.same_mem {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)} {d1 d2 : MachineData}
    (hrt : f.RtNow σ' bl d1) (hk : f.Keeps d1) {S : Nat} {G : BitVec 64 → Prop}
    (hpost : RtPost f.rt S σ' σ'' G d1 d2)
    (hown' : ∀ q, σ''.own q → σ'.own q ∨ (d1.dmem.get? q).isNone)
    (hlive : ∀ b, b ∈ σ''.live ↔ b ∈ σ'.live) (hh : HoleKept d1 d2) : f.RtNow σ'' bl d2 := by
  have hown : ∀ q, σ''.own q → f.Heapish q := fun q hq => by
    rcases hown' q hq with h | h
    · exact hrt.own q h
    · exact Fr.Keeps.heapish hk h
  refine ⟨hpost.rtAt, hown, fun b => (hlive b).trans (hrt.live b),
    fun b hb => ?_, hrt.hole.trans hh, hrt.threads.trans hpost.threads⟩
  obtain ⟨h1, h2, h3⟩ := hrt.handed b hb
  have hbl : b ∈ σ''.live := (hlive b).mpr ((hrt.live b).mpr (.inl hb))
  refine ⟨(hpost.2.2.1.2.2 b hbl).1, h2, fun i hi => ⟨(h3 i hi).1, ?_, (h3 i hi).2.2⟩⟩
  exact hpost.2.2.1.1 b hbl i hi

/-- **The runtime after no new block**, a call given `G` that leaves the runtime owning no byte it
did not own but unmapped ones: the live blocks unchanged, up to their order. -/
theorem RtNow.same_of {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)} {d1 d2 : MachineData}
    (hrt : f.RtNow σ' bl d1) (hk : f.Keeps d1) {S : Nat} {G : BitVec 64 → Prop}
    (hpost : RtPost f.rt S σ' σ'' G d1 d2)
    (hown' : ∀ q, σ''.own q → σ'.own q ∨ (d1.dmem.get? q).isNone) (hlive : σ''.live.Perm σ'.live)
    (hh : HoleKept d1 d2) : f.RtNow σ'' bl d2 :=
  hrt.same_mem hk hpost hown' (fun _ => hlive.mem_iff) hh


/-- **The runtime after no new block**: the live blocks unchanged. -/
theorem RtNow.same {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)} {d1 d2 : MachineData}
    (hrt : f.RtNow σ' bl d1) (hk : f.Keeps d1) {S : Nat}
    (hpost : RtPost f.rt S σ' σ'' (fun _ ↦ False) d1 d2) (hlive : σ''.live = σ'.live)
    (hh : HoleKept d1 d2) : f.RtNow σ'' bl d2 :=
  hrt.same_of hk hpost (fun q hq => (hpost.2.2.2.2.1 q hq).imp_right (·.resolve_right id)) (.of_eq hlive) hh

/-- **After an allocation**: a call from `d1` given `G` handed out `p`, `n` bytes (none of them
`G`'s), took the runtime from `σ'` to `σ''`, owning no byte it did not own but unmapped ones;
`RtNow` with the block live. -/
theorem RtNow.alloc_of (he : f.Ok) {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (hrt : f.RtNow σ' bl d1) (hk : f.Keeps d1) {S : Nat}
    {G : BitVec 64 → Prop} (hpost : RtPost f.rt S σ' σ'' G d1 d2)
    (hown' : ∀ q, σ''.own q → σ'.own q ∨ (d1.dmem.get? q).isNone) {S' : Nat} {p : BitVec 64}
    {n : Nat} (hH : Handed S' σ' σ'' (fun _ ↦ False) d1 d2 p n)
    (hlive : σ''.live.Perm ((p, n) :: σ'.live)) (hh : HoleKept d1 d2) :
    f.RtNow σ'' ((p, n) :: bl) d2 := by
  have hown : ∀ q, σ''.own q → f.Heapish q := fun q hq => by
    rcases hown' q hq with h | h
    · exact hrt.own q h
    · exact Fr.Keeps.heapish hk h
  refine ⟨hpost.rtAt, hown,
    fun b => by rw [hlive.mem_iff, List.mem_cons, hrt.live, List.mem_cons, or_assoc], fun b hb => ?_,
    hrt.hole.trans hh, hrt.threads.trans hpost.threads⟩
  simp only [List.mem_cons] at hb
  rcases hb with rfl | hb
  · refine ⟨hH.1, hH.2.1, fun i hi => ?_⟩
    obtain ⟨ho, hno, -⟩ := hH.2.2 i hi
    have hh : f.Heapish (p + BitVec.ofNat 64 i) := by
      rcases ho with h | h | h
      · exact hrt.own _ h
      · exact Fr.Keeps.heapish hk h
      · exact h.elim
    exact ⟨hh.elim .inl fun h => .inr (.inl h), hno, he.not_scratchRet_of_heapish hh⟩
  · obtain ⟨h1, h2, h3⟩ := hrt.handed b hb
    have hbl : b ∈ σ''.live :=
      hlive.mem_iff.2 (List.mem_cons_of_mem _ ((hrt.live b).mpr (.inl hb)))
    refine ⟨(hpost.2.2.1.2.2 b hbl).1, h2, fun i hi => ⟨(h3 i hi).1, ?_, (h3 i hi).2.2⟩⟩
    exact hpost.2.2.1.1 b hbl i hi


/-- **After an allocation**: `malloc` from `d1` handed out `p`, `n` bytes, and took the runtime
from `σ'` to `σ''`; `RtNow` with the block live. -/
theorem RtNow.alloc (he : f.Ok) {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (hrt : f.RtNow σ' bl d1) (hk : f.Keeps d1)
    (hpost : RtPost f.rt f.S σ' σ'' (fun _ ↦ False) d1 d2) {p : BitVec 64} {n : Nat}
    (hH : Handed f.S σ' σ'' (fun _ ↦ False) d1 d2 p n)
    (hlive : σ''.live = (p, n) :: σ'.live) (hh : HoleKept d1 d2) : f.RtNow σ'' ((p, n) :: bl) d2 :=
  hrt.alloc_of he hk hpost (fun q hq => (hpost.2.2.2.2.1 q hq).imp_right (·.resolve_right id)) hH
    (.of_eq hlive) hh

/-- **A call into the runtime is a `CallEff`**: from `d1` (RSP the frame's base, `RtNow`), its
`RtPost` with `G` given, `G` heapish; the caller's regions mapped and none of their bytes the
runtime's, on the callee's stack or in `G`. -/
theorem callEff_rt (he : f.Ok) {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (hrt : f.RtNow σ' bl d1) (hd : rspOf d1 = f.base)
    (hk0 : f.Keeps d1) {G : BitVec 64 → Prop} (hG : ∀ a, G a → f.Heapish a)
    (hpost : RtPost f.rt f.S σ' σ'' G d1 d2)
    {E : Env} {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬σ'.own (b + BitVec.ofNat 64 i) ∧ ¬scratch d1 f.S (b + BitVec.ofNat 64 i) ∧
        ¬G (b + BitVec.ofNat 64 i)) :
    CallEff E f.Out f.m0 B g' p clim (f.rtFoot σ' d1 G) d1 d2 f.rel where
  frame := hpost.2.2.2.1.mono fun a h => .inr (.inl h)
  rc a h := by
    rcases h with h | h | h | h
    · exact (hrt.own a h).elim (fun h => .inl (.inl h)) .inr
    · exact .inl (he.scratch_out hd h)
    · exact (hG a h).elim (fun h => .inl (.inl h)) .inr
    · exact (Fr.Keeps.heapish hk0 h).elim (fun h => .inl (.inl h)) .inr
  apart r b n hr i hi h := by
    rcases h with h | h | h | h
    · exact (happ r b n hr i hi).1 h
    · exact (happ r b n hr i hi).2.1 h
    · exact (happ r b n hr i hi).2.2 h
    · have := hmapped r b n hr i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  kept := hpost.keep.map_rt (f := fun R a => f.rtFoot σ' d1 G a ∧ (R a ∨ Unm f.m0 a))
    fun a h => ⟨.inl h, hrt.own a h⟩
  saved := hpost.1.1

/-- **A call into the runtime given `G` in the caller's limits** (its result): a `CallEff` whose
footprint is the runtime's alone, `G` among the bytes the call may write (`clim`). -/
theorem callEff_gift (he : f.Ok) {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (hrt : f.RtNow σ' bl d1) (hd : rspOf d1 = f.base)
    (hk0 : f.Keeps d1) {G : BitVec 64 → Prop}
    (hpost : RtPost f.rt f.S σ' σ'' G d1 d2)
    {E : Env} {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hGl : ∀ a, G a → InLim E clim a)
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬σ'.own (b + BitVec.ofNat 64 i) ∧ ¬scratch d1 f.S (b + BitVec.ofNat 64 i)) :
    CallEff E f.Out f.m0 B g' p clim (f.rtFoot σ' d1 fun _ ↦ False) d1 d2 f.rel where
  frame := hpost.2.2.2.1.mono fun a h => by
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inl (hGl a h)
    · exact .inr (.inl (.inr (.inr (.inr h))))
  rc a h := by
    rcases h with h | h | h | h
    · exact (hrt.own a h).elim (fun h => .inl (.inl h)) .inr
    · exact .inl (he.scratch_out hd h)
    · exact h.elim
    · exact (Fr.Keeps.heapish hk0 h).elim (fun h => .inl (.inl h)) .inr
  apart r b n hr i hi h := by
    rcases h with h | h | h | h
    · exact (happ r b n hr i hi).1 h
    · exact (happ r b n hr i hi).2 h
    · exact h
    · have := hmapped r b n hr i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  kept := hpost.keep.map_rt (f := fun R a => f.rtFoot σ' d1 (fun _ ↦ False) a ∧ (R a ∨ Unm f.m0 a))
    fun a h => ⟨.inl h, hrt.own a h⟩
  saved := hpost.1.1

end Fr

end

end ProverX64V3Clmul.Execute.SegRun
