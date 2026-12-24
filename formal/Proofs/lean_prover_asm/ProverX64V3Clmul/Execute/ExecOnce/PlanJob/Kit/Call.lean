module

public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Runtime.WriteSafe

/-!
# A function's call, its outer memory and the runtime along it (x86-64)

`SegRun.Args.Call`'s kit, for any function with a frame of `F` bytes below its entry's RSP (pushes,
locals and its callees' return slot) and callees with `S` bytes of stack below the frame:

- `Call`: the runtime, `S`, `F`, the runtime's state and the entry state; `Out` its outer memory
  (the runtime's at the entry, the callees' stack); `Heapish` the bytes an allocator may hand out;
  `Clean` a region the function may touch, as at the entry;
- `RtNow c σ' blocks d`: the runtime at `σ'` in `d`, its memory heapish, the function's live
  blocks `blocks` (handed out from the entry) before the caller's other live blocks `keep`;
- the facts of the entry (`Entry`, the runtime's precondition with `S + F` bytes): the frame clean,
  the callees' calls from the frame's base (`rtPre_call`, `callEff_rt`), the bytes the function may
  write (`safe_frame`, `safe_clean_got`);
- the runtime across its calls: no new block (`RtNow.same`), an allocation (`RtNow.alloc`), a free
  (`RtNow.free`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- A call of a function with a frame of `F` bytes. -/
structure Call where
  rt : Runtime
  S : Nat
  F : Nat
  σ : RtState
  m0 : MachineData

namespace Call

/-- The frame's base, `F` below the entry's RSP. -/
abbrev base (c : Call) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 c.F

end Call

/-- The function's outer memory: the runtime's, and the `S` bytes below the frame its callees use. -/
def Out (c : Call) (a : BitVec 64) : Prop :=
  c.σ.own a ∨ InRange (rspOf c.m0 - BitVec.ofNat 64 (c.S + c.F)) c.S a

/-- The bytes an allocator may hand out: the runtime's, or not data memory at the entry. -/
def Heapish (c : Call) (a : BitVec 64) : Prop := c.σ.own a ∨ Unm c.m0 a

/-- A region the function may touch, as it was at the entry: not wrapping, data memory, none of its
bytes outer memory. -/
def Clean (c : Call) (b : BitVec 64) (n : Nat) : Prop :=
  NoWrap b n ∧ Mapped c.m0.dmem b n ∧ ∀ i < n, ¬Out c (b + BitVec.ofNat 64 i)

/-- **The entry's facts**: the runtime's precondition with the frame and the callees' stack. -/
abbrev Entry [Kraken.Labels] (c : Call) : Prop := RtPre c.rt (c.S + c.F) c.σ c.m0

/-- The `n` bytes from `b` lie in the block `q`. -/
def Within (b : BitVec 64) (n : Nat) (q : BitVec 64 × Nat) : Prop :=
  q.1.toNat ≤ b.toNat ∧ b.toNat + n ≤ q.1.toNat + q.2

/-- **The runtime at `σ'` in `d`**: its state, its memory heapish, the live blocks the function's
`blocks` before the caller's `keep` (the entry's, less those the function took back), each of the
function's handed out from the entry. -/
structure RtNow [Kraken.Labels] (c : Call) (σ' : RtState) (keep blocks : List (BitVec 64 × Nat))
    (d : MachineData) : Prop where
  at' : RtAt c.rt σ' d.dmem
  own : ∀ p, σ'.own p → Heapish c p
  live : σ'.live = blocks ++ keep
  keep : ∀ b ∈ keep, b ∈ c.σ.live
  handed : ∀ b ∈ blocks, Handed (c.S + c.F) c.σ σ' (fun _ ↦ False) c.m0 d b.1 b.2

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

/-- A sub-range of a clean region is clean. -/
theorem Clean.sub {c : Call} {b : BitVec 64} {n o n' : Nat} (h : Clean c b n) (ho : o + n' ≤ n)
    (hn' : 0 < n') :
    Clean c (b + BitVec.ofNat 64 o) n' := by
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

/-- A window `[o, o + n)` of a block. -/
theorem within_of {q : BitVec 64 × Nat} (hnw : NoWrap q.1 q.2) {o n : Nat} (h : o + n ≤ q.2)
    (hn : 0 < n) : Within (q.1 + BitVec.ofNat 64 o) n q := by
  unfold NoWrap at hnw
  unfold Within
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

namespace Entry

variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

theorem rsp_toNat : (c.S + c.F) ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧
    (rspOf c.m0 - BitVec.ofNat 64 (c.S + c.F)).toNat = (rspOf c.m0).toNat - (c.S + c.F) ∧
    c.base.toNat = (rspOf c.m0).toNat - c.F := by
  have h1 := he.1.1
  have h2 := he.1.2.1
  have := (rspOf c.m0).isLt
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · simp only [Call.base]; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- The frame is clean: the stack below RSP and the return address, none of the runtime's, above
the callees' stack. -/
theorem frame_clean : Clean c c.base (c.F + 8) := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hb : c.base = rspOf c.m0 - BitVec.ofNat 64 (c.S + c.F) + BitVec.ofNat 64 c.S := by
    apply BitVec.eq_of_toNat_eq
    rw [h4, toNat_add_ofNat _ _ (by omega), h3]
    omega
  refine ⟨by unfold NoWrap; omega, fun i hi => ?_, fun i hi h => ?_⟩
  · rw [hb, addr_add]
    exact he.1.2.2 _ (by omega)
  · have hiN : (c.base + BitVec.ofNat 64 i).toNat = c.base.toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    rcases h with h | h
    · refine he.2.2.2.1 _ ?_ h
      unfold scratchRet
      rw [inRange_iff (by omega), hiN, h3]
      omega
    · rw [inRange_iff (by rw [h3]; omega), h3, hiN, h4] at h
      omega

omit [Kraken.Labels] he in
/-- A region the caller gives: data memory, not wrapping, none of the runtime's, off the call's
stack. -/
theorem clean_of {b : BitVec 64} {n : Nat} (hmap : Mapped c.m0.dmem b n) (hnw : NoWrap b n)
    (hno : ∀ i < n, ¬ c.σ.own (b + BitVec.ofNat 64 i))
    (hap : ∀ i < n, ¬ scratchRet c.m0 (c.S + c.F) (b + BitVec.ofNat 64 i)) : Clean c b n := by
  refine ⟨hnw, hmap, fun i hi h => ?_⟩
  rcases h with h | h
  · exact hno i hi h
  · refine hap i hi ?_
    unfold scratchRet InRange at *
    omega

/-- A clean region, not empty, is apart from the frame unless it meets the call's stack. -/
theorem clean_frame {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (hap : ∀ i < n, ¬ scratchRet c.m0 (c.S + c.F) (b + BitVec.ofNat 64 i)) :
    Apart c.base (c.F + 8) b n := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  refine apart_of_bytes (by omega) hn fun i hi hr => hap i hi ?_
  unfold scratchRet
  rw [inRange_iff (by omega), h4] at hr
  rw [inRange_iff (by rw [h3]; omega), h3]
  omega

/-- A GOT slot of the runtime is clean. -/
theorem got_clean {l : Label} (hl : l ∈ runtimeSyms) : Clean c (gotAddr l) 8 := by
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

/-! ## Calls from the frame's base -/

theorem base_sub : c.base - BitVec.ofNat 64 c.S = rspOf c.m0 - BitVec.ofNat 64 (c.S + c.F) := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  apply BitVec.eq_of_toNat_eq
  rw [h3, BitVec.toNat_sub, BitVec.toNat_ofNat, h4]
  omega

/-- A heapish byte is not on the call's stack or its return address. -/
theorem not_scratchRet_of_heapish {a : BitVec 64} (h : Heapish c a) :
    ¬scratchRet c.m0 (c.S + c.F) a := by
  intro hs
  rcases h with h | h
  · exact he.2.2.2.1 a hs h
  · obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
    unfold scratchRet at hs
    rw [inRange_iff (by rw [h3]; omega), h3] at hs
    have := he.1.2.2 ((a - (rspOf c.m0 - BitVec.ofNat 64 (c.S + c.F))).toNat) (by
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
    (h : scratchRet d c.S a) : scratchRet c.m0 (c.S + c.F) a := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  unfold scratchRet at h ⊢
  rw [hd, he.base_sub] at h
  rw [inRange_iff (by rw [h3]; omega), h3] at h ⊢
  omega

/-- The callee's stack is safe. -/
theorem safe_scratch {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p) {d : MachineData}
    (hd : rspOf d = c.base) {a : BitVec 64} (h : scratchRet d c.S a) : Safe σ' a := by
  refine ⟨fun ho => he.not_scratchRet_of_heapish (hown a ho) (he.scratch_sub hd h),
    fun ⟨l, hl, i, hi, he'⟩ => he.2.2.2.2.2 l hl i hi ?_⟩
  rw [← he']
  exact he.scratch_sub hd h

/-- **The runtime's precondition at a call** from the frame's base. -/
theorem rtPre_call {σ' : RtState} {keep bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' keep bl d) (hd : rspOf d = c.base) (hk : Kept c.m0.dmem d.dmem) :
    RtPre c.rt c.S σ' d := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  refine ⟨⟨?_, ?_, fun i hi => ?_⟩, hrt.at'.1, hrt.at'.2.1,
    fun p hp => (he.safe_scratch hrt.own hd hp).1, hrt.at'.2.2,
    fun l hl i hi h => (he.safe_scratch hrt.own hd h).2 ⟨l, hl, i, hi, rfl⟩⟩
  · rw [hd, h4]; omega
  · rw [hd, h4]; omega
  · rw [hd, he.base_sub]
    exact hk _ (he.1.2.2 i (by omega))

/-- A byte of a clean region is not on the callee's stack below the frame. -/
theorem not_scratch_clean {d : MachineData} (hd : rspOf d = c.base) {b : BitVec 64} {n : Nat}
    (hc : Clean c b n) {i : Nat} (hi : i < n) : ¬scratch d c.S (b + BitVec.ofNat 64 i) :=
  fun h => hc.2.2 i hi (he.scratch_out hd h)

/-- The frame's bytes are safe. -/
theorem safe_frame {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p) {i : Nat}
    (hi : i < c.F + 8) : Safe σ' (c.base + BitVec.ofNat 64 i) := by
  refine ⟨not_own_clean hown he.frame_clean hi, fun ⟨l, hl, j, hj, he'⟩ => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hnw := (he.2.2.2.2.1.1 l hl).2.1
  unfold NoWrap at hnw
  refine he.2.2.2.2.2 l hl j hj ?_
  rw [← he']
  unfold scratchRet
  rw [inRange_iff (by rw [h3]; omega), h3, toNat_add_ofNat _ _ (by omega), h4]
  omega

omit he in
/-- A clean region apart from the GOT slots is safe. -/
theorem safe_clean_got {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p) {b : BitVec 64}
    {n : Nat} (hc : Clean c b n) (hg : GotApart b n) {i : Nat} (hi : i < n) :
    Safe σ' (b + BitVec.ofNat 64 i) := by
  refine ⟨not_own_clean hown hc hi, fun ⟨l, hl, j, hj, he'⟩ => hg l hl j hj ?_⟩
  rw [← he']
  exact inRange_of_lt _ hi

end Entry

/-! ## The runtime -/

variable [Kraken.Labels] {c : Call}

/-- **The runtime after writes it allows**: none of the bytes written is the runtime's or a GOT
slot's. -/
theorem RtNow.keepW {σ' : RtState} {keep bl : List (BitVec 64 × Nat)} {d d' : MachineData}
    (h : RtNow c σ' keep bl d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hR : ∀ a, R a → Safe σ' a) : RtNow c σ' keep bl d' := by
  obtain ⟨⟨hinv, ⟨hla1, hla2, hla3⟩, ⟨hg1, hg2⟩⟩, hown, hlive, hkeep, hhand⟩ := h
  refine ⟨⟨c.rt.inv_frame σ' _ _ hinv fun p hp => hs p fun hr => (hR p hr).1 hp,
    ⟨hla1, hla2, fun b hb => ⟨mapped_kept hk (hla3 b hb).1, (hla3 b hb).2⟩⟩,
    ⟨fun l hl => ⟨⟨mapped_kept hk (hg1 l hl).1.1, ?_⟩, (hg1 l hl).2⟩, hg2⟩⟩, hown, hlive, hkeep,
    fun b hb => ⟨mapped_kept hk (hhand b hb).1, (hhand b hb).2⟩⟩
  rw [← (hg1 l hl).1.2]
  unfold wordOf
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [hs _ fun hr => (hR _ hr).2 ⟨l, hl, i, by simpa using hi, rfl⟩]

omit [Kraken.Labels] in
/-- The bytes of a block handed out from the entry are heapish. -/
theorem heapish_handed {σ' : RtState} {d : MachineData} {b : BitVec 64} {n : Nat}
    (h : Handed (c.S + c.F) c.σ σ' (fun _ ↦ False) c.m0 d b n) :
    ∀ i < n, Heapish c (b + BitVec.ofNat 64 i) :=
  fun i hi => ((h.2.2 i hi).1).elim .inl fun h => h.elim .inr False.elim

/-- The bytes of a function's block are heapish. -/
theorem RtNow.heapish {σ' : RtState} {keep bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' keep bl d) {b : BitVec 64 × Nat} (hb : b ∈ bl) :
    ∀ i < b.2, Heapish c (b.1 + BitVec.ofNat 64 i) :=
  heapish_handed (hrt.handed b hb)

/-- The bytes of a function's block are safe. -/
theorem RtNow.safe {σ' : RtState} {keep bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' keep bl d) {b : BitVec 64 × Nat} (hb : b ∈ bl) {i : Nat} (hi : i < b.2) :
    Safe σ' (b.1 + BitVec.ofNat 64 i) :=
  safe_live hrt.at' (by rw [hrt.live]; exact List.mem_append_left _ hb) hi

/-- The bytes of a live block are safe. -/
theorem RtNow.safe_live {σ' : RtState} {keep bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' keep bl d) {b : BitVec 64 × Nat} (hb : b ∈ σ'.live) {i : Nat}
    (hi : i < b.2) : Safe σ' (b.1 + BitVec.ofNat 64 i) :=
  ProverAsm.Runtime.safe_live hrt.at' hb hi

/-- A function block's window: its bytes heapish, safe, mapped. -/
theorem RtNow.within {σ' : RtState} {keep bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' keep bl d) {q : BitVec 64 × Nat} (hq : q ∈ bl) {b : BitVec 64} {n : Nat}
    (hw : Within b n q) :
    ∀ i < n, Heapish c (b + BitVec.ofNat 64 i) ∧ Safe σ' (b + BitVec.ofNat 64 i) ∧
      (d.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  intro i hi
  have hH := hrt.handed q hq
  have hnw := hH.2.1
  unfold NoWrap at hnw
  obtain ⟨h1, h2⟩ := hw
  have heq : b + BitVec.ofNat 64 i = q.1 + BitVec.ofNat 64 (b.toNat - q.1.toNat + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  rw [heq]
  exact ⟨hrt.heapish hq _ (by omega), hrt.safe hq (by omega), hH.1 _ (by omega)⟩

/-- The owned bytes after a call whose gift is heapish. -/
theorem own_after {σ' σ'' : RtState} {d1 d2 : MachineData} (hown : ∀ p, σ'.own p → Heapish c p)
    (hk : Kept c.m0.dmem d1.dmem) {S : Nat} {G : BitVec 64 → Prop} (hG : ∀ a, G a → Heapish c a)
    (hpost : RtPost c.rt S σ' σ'' G d1 d2) : ∀ q, σ''.own q → Heapish c q := fun q hq => by
  rcases hpost.2.2.2.2.1 q hq with h | h | h
  · exact hown q h
  · exact .inr (unm_of_kept hk h)
  · exact hG q h

/-- A function's block stays handed out across a call that keeps it live. -/
theorem handed_after {σ' σ'' : RtState} {d1 d2 : MachineData} {S : Nat} {G : BitVec 64 → Prop}
    (hpost : RtPost c.rt S σ' σ'' G d1 d2) {b : BitVec 64 × Nat}
    (hb : Handed (c.S + c.F) c.σ σ' (fun _ ↦ False) c.m0 d1 b.1 b.2) (hl : b ∈ σ''.live) :
    Handed (c.S + c.F) c.σ σ'' (fun _ ↦ False) c.m0 d2 b.1 b.2 := by
  obtain ⟨h1, h2, h3⟩ := hb
  exact ⟨mapped_kept hpost.1.2 h1, h2, fun i hi => ⟨(h3 i hi).1, hpost.2.2.1.1 b hl i hi, (h3 i hi).2.2⟩⟩

/-- **The runtime after no new block**: the live blocks unchanged. -/
theorem RtNow.same {σ' σ'' : RtState} {keep bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (hrt : RtNow c σ' keep bl d1) (hk : Kept c.m0.dmem d1.dmem)
    {S : Nat} {G : BitVec 64 → Prop} (hG : ∀ a, G a → Heapish c a)
    (hpost : RtPost c.rt S σ' σ'' G d1 d2) (hlive : σ''.live = σ'.live) :
    RtNow c σ'' keep bl d2 :=
  ⟨⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩, own_after hrt.own hk hG hpost,
    by rw [hlive, hrt.live], hrt.keep, fun b hb => handed_after hpost (hrt.handed b hb)
      (by rw [hlive, hrt.live]; exact List.mem_append_left _ hb)⟩

/-- **After an allocation**: a call from `d1` handed out `p`, `n` bytes, of the runtime's or
unmapped memory or of the gift `G` (heapish), and took the runtime from `σ'` to `σ''`; `RtNow` with
the block live, the blocks `ers` taken back. -/
theorem RtNow.alloc (he : Entry c) {σ' σ'' : RtState} {keep bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (hrt : RtNow c σ' keep bl d1) (hk : Kept c.m0.dmem d1.dmem)
    {S : Nat} {G : BitVec 64 → Prop} (hG : ∀ a, G a → Heapish c a)
    (hpost : RtPost c.rt S σ' σ'' G d1 d2) {p : BitVec 64} {n : Nat}
    (hH : Handed S σ' σ'' G d1 d2 p n) {bl' : List (BitVec 64 × Nat)}
    (hlive : σ''.live = (p, n) :: bl' ++ keep) (hbl : ∀ b ∈ bl', b ∈ bl) :
    RtNow c σ'' keep ((p, n) :: bl') d2 := by
  refine ⟨⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩, own_after hrt.own hk hG hpost, hlive,
    hrt.keep, fun b hb => ?_⟩
  simp only [List.mem_cons] at hb
  rcases hb with rfl | hb
  · refine ⟨hH.1, hH.2.1, fun i hi => ?_⟩
    obtain ⟨ho, hno, -⟩ := hH.2.2 i hi
    have hh : Heapish c (p + BitVec.ofNat 64 i) := by
      rcases ho with h | h | h
      · exact hrt.own _ h
      · exact .inr (unm_of_kept hk h)
      · exact hG _ h
    exact ⟨hh.elim .inl fun h => .inr (.inl h), hno, he.not_scratchRet_of_heapish hh⟩
  · exact handed_after hpost (hrt.handed b (hbl b hb))
      (by rw [hlive]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hb))

/-- **After a free** of the function's block `b`: the live blocks less it. -/
theorem RtNow.free {σ' σ'' : RtState} {keep bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (hrt : RtNow c σ' keep bl d1) (hk : Kept c.m0.dmem d1.dmem)
    {S : Nat} {b : BitVec 64 × Nat} (hb : b ∈ bl)
    (hpost : RtPost c.rt S σ' σ'' (InRange b.1 b.2) d1 d2) {bl' : List (BitVec 64 × Nat)}
    (hlive : σ''.live = bl' ++ keep) (hbl : ∀ x ∈ bl', x ∈ bl) : RtNow c σ'' keep bl' d2 := by
  have hG : ∀ a, InRange b.1 b.2 a → Heapish c a := fun a ha => by
    have hnw := (hrt.handed b hb).2.1
    unfold NoWrap at hnw
    rw [inRange_iff hnw] at ha
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b.1) (a := a) (n := b.2) ha.1 ha.2
    exact hrt.heapish hb i hi
  exact ⟨⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩, own_after hrt.own hk hG hpost, hlive, hrt.keep,
    fun x hx => handed_after hpost (hrt.handed x (hbl x hx))
      (by rw [hlive]; exact List.mem_append_left _ hx)⟩

/-- The footprint of a call into the runtime at `σ'` from `d1`. -/
def rtFoot (c : Call) (σ' : RtState) (d1 : MachineData) (G : BitVec 64 → Prop) (a : BitVec 64) :
    Prop :=
  σ'.own a ∨ scratch d1 c.S a ∨ G a ∨ (d1.dmem.get? a).isNone

/-- **A call into the runtime is a `CallEff`**: from `d1` (RSP the frame's base, `RtNow`), its
`RtPost` with `G` given, `G` heapish; the caller's regions mapped and none of their bytes the
runtime's, on the callee's stack or in `G`. -/
theorem callEff_rt (he : Entry c) {σ' σ'' : RtState} {keep bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (hrt : RtNow c σ' keep bl d1) (hd : rspOf d1 = c.base)
    (hk0 : Kept c.m0.dmem d1.dmem) {G : BitVec 64 → Prop} (hG : ∀ a, G a → Heapish c a)
    (hpost : RtPost c.rt c.S σ' σ'' G d1 d2)
    {E : Env} {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬σ'.own (b + BitVec.ofNat 64 i) ∧ ¬scratch d1 c.S (b + BitVec.ofNat 64 i) ∧
        ¬G (b + BitVec.ofNat 64 i)) :
    CallEff E (Out c) c.m0 B g' p clim (rtFoot c σ' d1 G) d1 d2 where
  frame := hpost.2.2.2.1.mono fun a h => .inr (.inl h)
  rc a h := by
    rcases h with h | h | h | h
    · exact (hrt.own a h).elim (fun h => .inl (.inl h)) .inr
    · exact .inl (he.scratch_out hd h)
    · exact (hG a h).elim (fun h => .inl (.inl h)) .inr
    · exact .inr (unm_of_kept hk0 h)
  apart r b n hr i hi h := by
    rcases h with h | h | h | h
    · exact (happ r b n hr i hi).1 h
    · exact (happ r b n hr i hi).2.1 h
    · exact (happ r b n hr i hi).2.2 h
    · have := hmapped r b n hr i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  kept := hpost.1.2
  saved := hpost.1.1

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Kit
