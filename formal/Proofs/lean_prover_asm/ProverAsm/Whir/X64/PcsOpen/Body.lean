module

public import ProverAsm.Contract.Whir.PcsOpen
public import ProverAsm.Runtime.X64.HeapTrack
public import Elf.X64.Sym.Cfg.RtKeep
public import ProverAsm.Whir.X64.PcsOpen.Cuts

/-!
# `pcs::open`'s memory between its calls

The code reads its frame, the `Committed`, the stack's `Vec`, the GOT slots and the caller's claims (`mineRs`). None of
these bytes is one that the runtime may change or hand out (`mine_base`), so everything else is the cuts' outer memory
(`Out`). A cut's facts have the heap (`HeapAt`): the blocks that the call holds, and their bytes.

- `heap_leaf`: the heap at a walk's leaf. `leaf_rsp`, `callee_rtPre`: a callee's stack and its runtime.
- `callEff`: a call into the runtime as the cuts' `CallEff`. `fresh_blk`: a block, or a part of one, as a new region.
- `cov_out`, `al_ok`: the ranges and the alignments that each edge asks for.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- The regions that the code reads, and its frame. -/
def mineRs [Kraken.Labels] (a : PcsOpenArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m0 - BitVec.ofNat 64 336, 344), (a.committed, committedBytes), (a.stackVec, 24), (gotAddr "malloc", 8),
    (gotAddr "memcpy", 8), (gotAddr "free", 8), (a.claims, stackClaimBytes * a.rest.length)]

/-- The cuts' outer memory. -/
def Out [Kraken.Labels] (a : PcsOpenArgs) (m0 : MachineData) (q : BitVec 64) : Prop := ¬InRegions (mineRs a m0) q

/-- The cuts have no heap part. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- An address less `n` bytes. -/
theorem sub_nat {x : BitVec 64} {n : Nat} (h : n ≤ x.toNat) : (x - BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega)]
  omega

/-- The heap in a cut's facts: the call holds the blocks `new`, pairwise apart, which hold the strings `txt`. -/
def HeapAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (old new : List (BitVec 64 × Nat))
    (txt : List (BitVec 64 × List UInt8)) (d : MachineData) : Prop :=
  (∃ σ, Heap rt σ0 m0 (scratchRet m0 S) old new txt σ d) ∧ d.df = false ∧
    new.Pairwise fun x y => Apart x.1 x.2 y.1 y.2

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp tb cell : BitVec 64}
  {sc : Scratches} {a : PcsOpenArgs} {m0 : MachineData}

/-! ## The entry's facts -/

/-- What the body uses of the entry. -/
structure Entry (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) : Prop where
  rtPre : RtPre rt S σ0 m0
  align : (rspOf m0).toNat % 16 = 8
  df : m0.df = false
  rsi : reg m0 .rsi = a.committed
  com : CommittedAt m0.dmem a.committed a.dataBufs a.μ a.ρ a.stack a.zBuf a.z a.v
  vec : VecKAt m0.dmem a.stackVec a.stackBuf a.stack
  cls : StackClaimsAt m0.dmem a.claims a.claimPtrs (a.rest.map (pointOf a.μ))
  ood : a.oodBlock m0.dmem ∈ σ0.live
  regs : Regions σ0 m0 S (a.regions ++ a.owned ++ [a.oodBlock m0.dmem] ++ a.psBufs.blocks)
  qs : QueriesAt m0.dmem
  qo : OffStack m0 S queriesRegion.1 queriesRegion.2
  adm : Whir.Admissible a.μ a.ρ
  rdx : reg m0 .rdx = a.stackVec
  len : a.stack.length = a.nLanes * 2 ^ (a.μ - 6)
  lanes : a.nLanes ≤ 64
  rcx : reg m0 .rcx = a.claims
  r8 : (reg m0 .r8).toNat = a.rest.length
  zlen : a.z.length = a.μ

theorem entryOf (h : PcsOpenPre rt S σ0 T pool wp tb cell sc a m0) : Entry rt S σ0 a m0 := by
  obtain ⟨h1, -, h2, h3, -, -, h10, h11, -, -, -, -, -, -, h4, h5, h12, h18, h13, h6, h14, -, h15, h16, h17, h7,
    -, -, -, -, -, -, -, -, -, h8, -, -, h9, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩

variable (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S)
include hE

theorem stk : S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 := ⟨hE.rtPre.1.1, hE.rtPre.1.2.1⟩

/-- RSP less at most `S` bytes. -/
theorem rsp_sub {n : Nat} (hn : n ≤ S) : (rspOf m0 - BitVec.ofNat 64 n).toNat = (rspOf m0).toNat - n := by
  have := (stk hE).1
  exact sub_nat (by omega)

/-- A byte of the entry's stack, by its number. -/
theorem scr_iff {q : BitVec 64} : scratchRet m0 S q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8
    := by
  have h := stk hE
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hE le_rfl]; omega), rsp_sub hE le_rfl]
  omega

/-- The stack's bytes are none that the runtime may change, and none of a GOT slot. -/
theorem stOk {old : List (BitVec 64 × Nat)} (ho : ∀ b ∈ old, b = a.oodBlock m0.dmem) :
    StOk σ0 m0 old (scratchRet m0 S) := by
  intro q hq
  refine ⟨fun h => ?_, fun l hl i hi he => hE.rtPre.2.2.2.2.2 l hl i hi (he ▸ hq)⟩
  rcases h with h | h | ⟨b, hb, h⟩
  · exact hE.rtPre.2.2.2.1 q hq h
  · obtain ⟨i, hi, rfl⟩ := exists_off (b := (rspOf m0 - BitVec.ofNat 64 S, S + 8)) hq
    exact not_none_of_some (hE.rtPre.1.2.2 i hi) h
  · rw [ho b hb] at h
    obtain ⟨h1, h2⟩ := (hE.regs.1 (a.oodBlock m0.dmem) (by simp)).1
    have h3 := stk hE
    refine not_both_of_apart h2 h1 (?_ : NoWrap _ _) h hq
    unfold NoWrap
    rw [rsp_sub hE le_rfl]
    omega

/-- The regions of the caller's that the code reads are data memory. -/
theorem read_mapped {r : BitVec 64 × Nat} (hr : r ∈ [(a.committed, committedBytes), (a.stackVec, 24),
    (a.claims, stackClaimBytes * a.rest.length)]) : Mapped m0.dmem r.1 r.2 := by
  have word : ∀ {x : BitVec 64} {n : Nat}, UsizeAt m0.dmem x n → Mapped m0.dmem x 8 := fun h i hi => by
    have h' := h.2 i (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi)
    rw [h']
    rfl
  have two : ∀ {x : BitVec 64} {n k : Nat}, Mapped m0.dmem x n → Mapped m0.dmem (off x n) k → Mapped m0.dmem x (n +
      k) :=
    fun {_ n _} h1 h2 i hi => by
      by_cases h : i < n
      · exact h1 i h
      · have := h2 (i - n) (by omega)
        rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hE.com.1
  · obtain ⟨⟨c, h0, h8, h16, -⟩, -⟩ := hE.vec
    exact two (n := 16) (two (n := 8) (word h0) (word h8)) (word h16)
  · intro i hi
    obtain ⟨-, hl, hc⟩ := hE.cls
    rw [List.length_map] at hl
    have hk : i / stackClaimBytes < a.rest.length := Nat.div_lt_of_lt_mul hi
    obtain ⟨⟨⟨c, h0, h8, h16, -⟩, -⟩, h24, h32⟩ := hc (i / stackClaimBytes) (by simpa using hk) (by omega)
    have hv : Mapped m0.dmem (off (off a.claims (stackClaimBytes * (i / stackClaimBytes))) 32) 24 := fun j hj => by
      rw [h32 j (by rw [show ∀ x : E, x.toBytes.length = 24 from fun _ => rfl]; exact hj)]
      rfl
    have := two (n := 32) (two (n := 24) (two (n := 16) (two (n := 8) (word h0) (word h8)) (word h16)) (word h24)) hv
      (i % stackClaimBytes) (Nat.mod_lt _ (by decide))
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this

/-- The caller's regions that the code reads: off the stack, none of the runtime's, apart from the old point. -/
theorem read_facts {r : BitVec 64 × Nat} (hr : r ∈ [(a.committed, committedBytes), (a.stackVec, 24),
    (a.claims, stackClaimBytes * a.rest.length)]) : OffStack m0 S r.1 r.2 ∧ (∀ i < r.2, ¬σ0.own (off r.1 i)) ∧
      Apart r.1 r.2 (a.oodBlock m0.dmem).1 (a.oodBlock m0.dmem).2 := by
  have hm : r ∈ a.regions := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    unfold PcsOpenArgs.regions
    rcases hr with rfl | rfl | rfl <;> simp
  have h1 := hE.regs.1 r (by simp [hm])
  refine ⟨h1.1, h1.2.1, ?_⟩
  have h2 := hE.regs.2
  rw [List.append_assoc, List.append_assoc, List.pairwise_append] at h2
  exact h2.2.2 r hm _ (by simp)

/-- **The bytes that the code reads are none that the runtime may change.** -/
theorem mine_base (hS : 336 ≤ S) {old : List (BitVec 64 × Nat)} (ho : ∀ b ∈ old, b = a.oodBlock m0.dmem)
    {q : BitVec 64} (hq : InRegions (mineRs a m0) q) : ¬HeapBase σ0 m0 old q := by
  obtain ⟨r, hr, hin⟩ := hq
  have key : r = (rspOf m0 - BitVec.ofNat 64 336, 344) ∨ (∃ l ∈ runtimeSyms, r = (gotAddr l, 8)) ∨
      r ∈ [(a.committed, committedBytes), (a.stackVec, 24), (a.claims, stackClaimBytes * a.rest.length)] := by
    simp only [mineRs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h | h | h | h | h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inl ⟨"malloc", by decide, h⟩)
    · exact .inr (.inl ⟨"memcpy", by decide, h⟩)
    · exact .inr (.inl ⟨"free", by decide, h⟩)
    · exact .inr (.inr (.inr (.inr h)))
  rcases key with rfl | ⟨l, hl, rfl⟩ | hr
  · refine ((stOk hE ho) q ?_).1
    have h := stk hE
    rw [scr_iff hE]
    rw [inRange_iff (by rw [rsp_sub hE hS]; omega), rsp_sub hE hS] at hin
    omega
  · obtain ⟨i, hi, rfl⟩ := exists_off hin
    have hg := hE.rtPre.2.2.2.2.1
    rintro (h | h | ⟨b, hb, h⟩)
    · exact (hg.1 l hl).2.2 i hi h
    · exact not_none_of_some ((hg.1 l hl).1.1 i hi) h
    · rw [ho b hb] at h
      exact hg.2.1 _ hE.ood l hl i hi h
  · obtain ⟨i, hi, rfl⟩ := exists_off hin
    obtain ⟨h1, h2, h3⟩ := read_facts hE hr
    rintro (h | h | ⟨b, hb, h⟩)
    · exact h2 i hi h
    · exact not_none_of_some (read_mapped hE hr i hi) h
    · rw [ho b hb] at h
      exact not_both_of_apart h3 h1.1 (hE.regs.1 (a.oodBlock m0.dmem) (by simp)).1.1 hin h

/-- What the runtime may change is outer memory. -/
theorem base_out (hS : 336 ≤ S) {old : List (BitVec 64 × Nat)} (ho : ∀ b ∈ old, b = a.oodBlock m0.dmem)
    {q : BitVec 64} (hq : HeapBase σ0 m0 old q) : Out a m0 q := fun h => mine_base hE hS ho h hq

/-- The stack below the frame is outer memory. -/
theorem below_out (hS : 336 ≤ S) {q : BitVec 64} (h1 : (rspOf m0).toNat - S ≤ q.toNat)
    (h2 : q.toNat < (rspOf m0).toNat - 336) : Out a m0 q := by
  have h := stk hE
  have hq : scratchRet m0 S q := (scr_iff hE).mpr (by omega)
  rintro ⟨r, hr, hin⟩
  simp only [mineRs, List.mem_cons, List.not_mem_nil, or_false] at hr
  have got : ∀ l ∈ runtimeSyms, ¬InRange (gotAddr l) 8 q := fun l hl hin => by
    obtain ⟨i, hi, rfl⟩ := exists_off (b := (gotAddr l, 8)) hin
    exact hE.rtPre.2.2.2.2.2 l hl i hi hq
  have reads : ∀ r ∈ [(a.committed, committedBytes), (a.stackVec, 24), (a.claims, stackClaimBytes * a.rest.length)],
      ¬InRange r.1 r.2 q := fun r hr hin => by
    obtain ⟨h1, h2⟩ := (read_facts hE hr).1
    refine not_both_of_apart h2 h1 (?_ : NoWrap _ _) hin hq
    unfold NoWrap
    rw [rsp_sub hE le_rfl]
    omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [inRange_iff (by rw [rsp_sub hE hS]; omega), rsp_sub hE hS] at hin
    omega
  · exact reads _ (by simp) hin
  · exact reads _ (by simp) hin
  · exact got _ (by decide) hin
  · exact got _ (by decide) hin
  · exact got _ (by decide) hin
  · exact reads _ (by simp) hin

/-- `RSP mod 16` at the frame's base. -/
theorem base_align (hS : 336 ≤ S) : (rspOf m0 - BitVec.ofNat 64 336).toNat % 16 = 8 := by
  have := hE.align
  have := (stk hE).1
  rw [rsp_sub hE hS]
  omega

omit [Kraken.Labels] hE in
theorem and15 {x : BitVec 64} (h : x.toNat % 16 = 0) : (x &&& BitVec.ofNat 64 15).toNat < 1 := by
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **The alignments of the cuts** hold in each environment whose region 0 is the frame. -/
theorem al_ok (hS : 336 ≤ S) {env : Env} (hb : env.base 0 = rspOf m0 - BitVec.ofNat 64 336) :
    ∀ q ∈ alB, (q.1.eval env).toNat < q.2 := by
  have h := base_align hE hS
  have h1 := (stk hE).1
  have h2 := (stk hE).2
  have key : ∀ o : Nat, o % 16 = 8 → o < 336 →
      ((rspOf m0 - BitVec.ofNat 64 336 + BitVec.ofInt 64 (o : Int)) &&& BitVec.ofNat 64 15).toNat < 1 := fun o ho hlt =>
    and15 (by
      rw [BitVec.ofInt_natCast, toNat_add_ofNat _ _ (by rw [rsp_sub hE hS]; omega)]
      omega)
  intro q hq
  simp only [alB, alignFactAt, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show ((env.base 0 + BitVec.ofInt 64 ((152 : Nat) : Int)) &&& BitVec.ofNat 64 15).toNat < 1
    rw [hb]
    exact key 152 (by decide) (by decide)
  · show ((env.base 0 + BitVec.ofInt 64 ((216 : Nat) : Int)) &&& BitVec.ofNat 64 15).toNat < 1
    rw [hb]
    exact key 216 (by decide) (by decide)
  · show ((env.base 0 + BitVec.ofInt 64 ((264 : Nat) : Int)) &&& BitVec.ofNat 64 15).toNat < 1
    rw [hb]
    exact key 264 (by decide) (by decide)

end

/-! ## Leaves -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {a : PcsOpenArgs} {m0 : MachineData} {k : Nat} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {rel : Option (BitVec 64 → Prop)} {old new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)}

omit [Host] in
/-- The frame's base. -/
theorem base17 (hf : Fixed m0 336 g) : g 17 = rspOf m0 - BitVec.ofNat 64 336 := by
  rw [← hf.base, BitVec.add_sub_cancel]

/-- A range that a leaf may write: in the frame, or in a region that lies in a block of `new`. -/
def RangeOk (A : Cut2) (g : Nat → BitVec 64) (new : List (BitVec 64 × Nat)) (q : Nat × Nat × Nat) : Prop :=
  (A.rs[q.1]? = some (17, 344) ∧ q.2.2 ≤ 344) ∨ ∃ b n, (A.regions g)[q.1]? = some (b, n) ∧ q.2.2 ≤ n ∧ NoWrap b n ∧
    ∃ x ∈ new, ∀ i < n, InRange x.1 x.2 (b + BitVec.ofNat 64 i)

/-- A byte of such ranges is on the stack or in a block. -/
theorem range_ok (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) (hf : Fixed m0 336 g) {d : MachineData}
    {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, RangeOk A g new q) {q : BitVec 64}
    (h : InLim (A.envAt k g d) lim q) : scratchRet m0 S q ∨ ∃ x ∈ new, InRange x.1 x.2 q := by
  obtain ⟨p, hp, b, n, hb, h1, h2⟩ := h
  have hb' : (A.regions g)[p.1]? = some (b, n) := hb
  rcases hl p hp with ⟨hr, h3⟩ | ⟨b', n', hb2, h3, hnw, x, hx, hin⟩
  · left
    rw [Cut.regions_get, hr] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    rw [base17 hf, rsp_sub hE hS] at h1 h2
    have := (stk hE).1
    exact (scr_iff hE).mpr (by omega)
  · right
    rw [hb', Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    unfold NoWrap at hnw
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := q) (n := n) (by omega) (by omega)
    exact ⟨x, hx, hin i hi⟩

/-- **The heap at a leaf**: its writes are in the frame and in the call's blocks. `txt'` are the strings that the
writes miss, and new ones. -/
theorem heap_leaf (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) (ho : ∀ b ∈ old, b = a.oodBlock m0.dmem)
    (hA : At2 k m0 336 (Out a m0) NoH A P g st rel) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : ∀ q ∈ lim, RangeOk A g new q)
    (hH : HeapAt rt S σ0 m0 old new txt st.data) {txt' : List (BitVec 64 × List UInt8)}
    (ht : ∀ t ∈ txt', (t ∈ txt ∧ ∀ i < t.2.length, ¬InLim (A.envAt k g st.data) lim (t.1 + BitVec.ofNat 64 i)) ∨
      (∃ b ∈ new, TxtIn t b) ∧ BytesAt st1.data.dmem t.1 t.2) : HeapAt rt S σ0 m0 old new txt' st1.data := by
  obtain ⟨⟨σ, h⟩, hdf, hpw⟩ := hH
  exact ⟨⟨σ, h.write (stOk hE ho) (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf)
    (fun q hq => range_ok hE hS hA.fixed hl hq) ht⟩, hm.df.trans hdf, hpw⟩

/-- RSP at a call's leaf. -/
theorem leaf_rsp (hA : At2 k m0 336 (Out a m0) NoH A P g st rel) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (h0 : A.rs[0]? = some (17, 344))
        (hr : Sy.reg .rsp = some (.ptr 0 0)) :
    rspOf st1.data = rspOf m0 - BitVec.ofNat 64 336 := by
  rw [show rspOf st1.data = _ from hm.regs .rsp _ hr]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (show (A.envAt k g st.data).regions[0]? = some (g 17, 344) from by
      show (A.regions g)[0]? = _
      rw [Cut.regions_get, h0]; rfl), base17 hA.fixed]
  exact BitVec.add_zero _

/-! ## Calls -/

omit [Host] in
/-- A callee's stack is on the entry's. -/
theorem callee_scr [Kraken.Labels] (hE : Entry rt S σ0 a m0) {Sg : Nat} (hSg : Sg + 336 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 336) {q : BitVec 64} (hq : scratchRet d Sg q) :
    (rspOf m0).toNat - 336 - Sg ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 336 + 8 := by
  have h := stk hE
  have h1 := rsp_sub hE (n := 336) (by omega)
  have h2 : (rspOf m0 - BitVec.ofNat 64 336 - BitVec.ofNat 64 Sg).toNat = (rspOf m0).toNat - 336 - Sg := by
    rw [sub_nat (by rw [h1]; omega), h1]
  unfold scratchRet at hq
  rw [hd, inRange_iff (by omega), h2] at hq
  omega

omit [Host] in
theorem scratch_ret {d : MachineData} {Sg : Nat} {q : BitVec 64} (h : scratch d Sg q) : scratchRet d Sg q :=
  Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

omit [Host] in
/-- A callee's scratch stack is below the frame. -/
theorem callee_below [Kraken.Labels] (hE : Entry rt S σ0 a m0) {Sg : Nat} (hSg : Sg + 336 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 336) {q : BitVec 64} (hq : scratch d Sg q) :
    q.toNat < (rspOf m0).toNat - 336 := by
  have h := stk hE
  have h1 := rsp_sub hE (n := 336) (by omega)
  have h2 : (rspOf m0 - BitVec.ofNat 64 336 - BitVec.ofNat 64 Sg).toNat = (rspOf m0).toNat - 336 - Sg := by
    rw [sub_nat (by rw [h1]; omega), h1]
  unfold scratch at hq
  rw [hd, inRange_iff (by omega), h2] at hq
  omega

omit [Host] in
theorem callee_st [Kraken.Labels] (hE : Entry rt S σ0 a m0) {Sg : Nat} (hSg : Sg + 336 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 336) {q : BitVec 64} (hq : scratchRet d Sg q) : scratchRet m0 S q := by
  have := callee_scr hE hSg hd hq
  exact (scr_iff hE).mpr (by omega)

omit [Host] in
/-- **A callee's runtime precondition.** -/
theorem callee_rtPre [Kraken.Labels] (hE : Entry rt S σ0 a m0) (ho : ∀ b ∈ old, b = a.oodBlock m0.dmem) {Sg : Nat}
    (hSg : Sg + 336 ≤ S) {σ : RtState} {d : MachineData} (h : Heap rt σ0 m0 (scratchRet m0 S) old new txt σ d)
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 336) : RtPre rt Sg σ d := by
  have h0 := stk hE
  have h1 := rsp_sub hE (n := 336) (by omega)
  refine ⟨⟨by rw [hd, h1]; omega, by rw [hd, h1]; omega, fun i hi => ?_⟩, h.rtAt.1, h.rtAt.2.1,
    fun q hq hw => ((stOk hE ho) q (callee_st hE hSg hd hq)).1 (h.own q hw), h.rtAt.2.2,
    fun l hl i hi hq => ((stOk hE ho) _ (callee_st hE hSg hd hq)).2 l hl i hi rfl⟩
  have hq : scratchRet d Sg (rspOf d - BitVec.ofNat 64 Sg + BitVec.ofNat 64 i) := inRange_lt hi
  have hn := ((stOk hE ho) _ (callee_st hE hSg hd hq)).1
  cases he : d.dmem.get? (rspOf d - BitVec.ofNat 64 Sg + BitVec.ofNat 64 i) with
  | none => exact absurd (h.none (by rw [he]; rfl)) hn
  | some _ => rfl

/-- **A call into the runtime as the cuts' `CallEff`**: it writes the ranges `clim` and the bytes `Gx`, which the
runtime may change; the caller's regions are read by the code or lie in blocks that hold no byte of `Gx`. -/
theorem callEff (hE : Entry rt S σ0 a m0) (ho : ∀ b ∈ old, b = a.oodBlock m0.dmem) {Sg : Nat} (hSg : Sg + 336 ≤ S)
    {old' : List (BitVec 64 × Nat)} (ho' : ∀ b ∈ old', b = a.oodBlock m0.dmem)
    {σ σ' : RtState} {d1 d2 : MachineData} (h : Heap rt σ0 m0 (scratchRet m0 S) old new txt σ d1)
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 336) {G Gr Gx : BitVec 64 → Prop} (hp : RtPostRel rt Sg σ σ' G Gr d1 d2)
    {E : Env} {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hG : ∀ q, G q → InLim E clim q ∨ Gx q) (hGx : ∀ q, Gx q → HeapBase σ0 m0 old' q) (hGr : ∀ q, Gr q → Gx q)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → ∀ i < n,
      InRegions (mineRs a m0) (b + BitVec.ofNat 64 i) ∨
        ∃ x ∈ new, InRange x.1 x.2 (b + BitVec.ofNat 64 i) ∧ ¬Gx (b + BitVec.ofNat 64 i)) :
    CallEff E (Out a m0) m0 B g' p clim (fun q => σ.own q ∨ scratch d1 Sg q ∨ Gx q ∨ (d1.dmem.get? q).isNone) d1 d2
      (rtRel (Out a m0)) := by
  have hS : 336 ≤ S := by omega
  have hrc : ∀ q, (σ.own q ∨ scratch d1 Sg q ∨ Gx q ∨ (d1.dmem.get? q).isNone) → Out a m0 q := fun q hq => by
    rcases hq with hq | hq | hq | hq
    · exact base_out hE hS ho (h.own q hq)
    · exact below_out hE hS ((scr_iff hE).mp (callee_st hE hSg hd (scratch_ret hq))).1 (callee_below hE hSg hd hq)
    · exact base_out hE hS ho' (hGx q hq)
    · exact base_out hE hS ho (h.none hq)
  refine ⟨hp.2.2.2.1.mono fun q hq => ?_, fun q hq => .inl (hrc q hq), fun r b n hr i hi hq => ?_,
    KeptOff.map_rt (f := fun R q => (σ.own q ∨ scratch d1 Sg q ∨ Gx q ∨ (d1.dmem.get? q).isNone) ∧ (R q ∨ Unm m0 q))
      hp.1.2 (fun q hq => ?_), hp.1.1⟩
  · rcases hq with hq | hq | hq | hq
    · exact .inr (.inl (.inl hq))
    · exact .inr (.inl (.inr (.inl hq)))
    · exact (hG q hq).imp_right fun hq => .inl (.inr (.inr (.inl hq)))
    · exact .inr (.inl (.inr (.inr (.inr hq))))
  · rcases hreg r b n hr i hi with h' | ⟨x, hx, hin, hn⟩
    · exact hrc _ hq h'
    · have hb := h.blk hx hin
      rcases hq with hq | hq | hq | hq
      · exact hb.2 hq
      · exact h.st_off (stOk hE ho) hx hin (callee_st hE hSg hd (scratch_ret hq))
      · exact hn hq
      · exact not_none_of_some hb.1 hq
  · have hq' : σ.own q ∨ scratch d1 Sg q ∨ Gx q ∨ (d1.dmem.get? q).isNone :=
      hq.elim .inl fun hq => .inr (.inr (.inl (hGr q hq)))
    exact ⟨hq', .inl (hrc q hq')⟩

/-! ## What the edges ask -/

/-- **The ranges that a cut or a leaf may have changed** are in the next cut's frame, or outer memory. -/
theorem cov_out (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) (ho : ∀ b ∈ old, b = a.oodBlock m0.dmem) {B : Cut2}
    {g' : Nat → BitVec 64} {d d' : MachineData} (hf' : g' 17 = g 17) (hB : B.rs[0]? = some (17, 344))
    (hB' : dF ∈ B.dirty) {L : List (Nat × Nat × Nat)}
    (hL : ∀ q ∈ L, (A.rs[q.1]? = some (17, 344) ∧ q.2.2 ≤ 336) ∨ ∀ b n, (A.regions g)[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ NoWrap b n ∧ ∀ i < n, HeapBase σ0 m0 old (b + BitVec.ofNat 64 i) ∨ Out a m0 (b + BitVec.ofNat 64 i)) :
    ∀ q, InLim (A.envAt k g d) L q ∨ False → InLim (B.envAt k g' d') B.dirty q ∨ False ∨ Out a m0 q := by
  rintro q (⟨p, hp, b, n, hb, h1, h2⟩ | h)
  · have hb' : (A.regions g)[p.1]? = some (b, n) := hb
    rcases hL p hp with ⟨hr, h3⟩ | hr
    · left
      rw [Cut.regions_get, hr] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      refine ⟨dF, hB', g' 17, 344, ?_, ?_, ?_⟩
      · show (B.regions g')[0]? = _
        rw [Cut.regions_get, hB]
        rfl
      · rw [hf']
        simp only at h1 ⊢
        omega
      · rw [hf']
        simp only at h2 ⊢
        omega
    · obtain ⟨h3, hnw, hi⟩ := hr b n hb'
      unfold NoWrap at hnw
      obtain ⟨i, hlt, rfl⟩ := addr_of_range (b := b) (a := q) (n := n) (by omega) (by omega)
      exact .inr (.inr ((hi i hlt).elim (base_out hE hS ho) id))
  · exact h.elim

end

end

end ProverAsm.Whir.X64.PcsOpen
