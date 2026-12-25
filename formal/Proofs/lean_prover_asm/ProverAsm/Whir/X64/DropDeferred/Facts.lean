module

public import ProverAsm.Whir.X64.DropDeferred.Cuts
public import ProverAsm.Contract.Whir.DropDeferred
public import ProverAsm.Ntt.X64.RebuildNext.Scan

/-!
# The drop of the deferred ring-switch outputs, x86v3clmul: the call, its facts

A call (`Call`) and the entry's facts by name (`Entry`); the outer memory `Out` (the runtime's, the
stack below the frame, the `point` blocks); the regions the function touches (`Clean`); the
runtime's state after the first `k` outputs (`St`); the blocks freed so far (`pointBlocks_take_succ`,
`mem_foldl_erase`).
-/

namespace ProverAsm.Whir.X64.DropDeferred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Contract.Whir.DropDeferred
open ProverAsm.Ntt.X64.RebuildNext (inRange_of_lt toNat_off)

@[expose] public section

/-! ## The call -/

/-- A call of the drop: the runtime and `free`'s stack, the runtime's state, the iterator, the entry
state. -/
structure Call where
  rt : Runtime
  S : Nat
  σ : RtState
  x : Iter
  m0 : MachineData

namespace Call

/-- The call's stack. -/
abbrev n (c : Call) : Nat := dropStack c.S

/-- The iterator's address. -/
abbrev it (c : Call) : BitVec 64 := reg c.m0 .rdi

/-- The outputs left. -/
abbrev len (c : Call) : Nat := c.x.rest.length

/-- The bytes of the outputs left. -/
abbrev arr (c : Call) : Nat := elemSize * c.len

/-- The frame's base, `frameSize` below the entry's RSP. -/
abbrev base (c : Call) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 frameSize

/-- The `point` blocks. -/
abbrev pbs (c : Call) : List (BitVec 64 × Nat) := pointBlocks c.x.rest

end Call

/-- The function's outer memory: the runtime's, the `S` bytes below the frame that `free` uses, and
the `point` blocks, which the calls of `free` hand back. -/
def Out (c : Call) (a : BitVec 64) : Prop :=
  c.σ.own a ∨ InRange (rspOf c.m0 - BitVec.ofNat 64 c.n) c.S a ∨ ∃ b ∈ c.pbs, InRange b.1 b.2 a

/-- A region the function may touch, as it was at the entry: not wrapping, data memory, none of
its bytes outer memory. -/
def Clean (c : Call) (b : BitVec 64) (n : Nat) : Prop :=
  NoWrap b n ∧ Mapped c.m0.dmem b n ∧ ∀ i < n, ¬Out c (b + BitVec.ofNat 64 i)

/-- **The entry's facts**, from `DropPre`, by name. -/
structure Entry [Kraken.Labels] (c : Call) : Prop where
  stack : StackOk c.m0 c.n
  inv : c.rt.Inv c.σ c.m0.dmem
  liveApart : LiveApart c.σ
  scr : ∀ p, scratch c.m0 c.n p → ¬c.σ.own p
  got : GotAt c.m0 c.n ([(c.it, 32), (c.x.cur, c.arr)] ++ c.pbs) ["free"]
  iter : IterAt c.m0.dmem c.it c.x
  itOff : OffStack c.m0 c.n c.it 32
  arrOff : OffStack c.m0 c.n c.x.cur c.arr
  itOwn : ∀ i < 32, ¬c.σ.own (off c.it i)
  arrOwn : ∀ i < c.arr, ¬c.σ.own (off c.x.cur i)
  blk : ∀ b ∈ blocks c.x, b ∈ c.σ.live ∧ b.1 ≠ 0 ∧ OffStack c.m0 c.n b.1 b.2
  nodup : (blocks c.x).Nodup
  pap : ∀ b ∈ c.pbs, Apart b.1 b.2 c.it 32 ∧ Apart b.1 b.2 c.x.cur c.arr
  retGot : ∀ p, InRange (rspOf c.m0) 8 p ∨ InRange (gotAddr "free") 8 p → ¬c.σ.own p

theorem Entry.of [Kraken.Labels] {c : Call} (h : DropPre c.rt c.S c.σ c.x c.m0) : Entry c :=
  let ⟨⟨hs, hi, hl, hscr⟩, hgot, hit, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  ⟨hs, hi, hl, hscr, hgot, hit, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **After the call's first `k` outputs**: the runtime at some `σj` holds in memory, its live
blocks are the entry's but the `point` blocks of those outputs, and it owns only what it owned,
what was not data memory, and `point` blocks. -/
def St (c : Call) (k : Nat) (d : MachineData) : Prop :=
  ∃ σj : RtState, c.rt.Inv σj d.dmem ∧ LiveApart σj ∧
    σj.live = (pointBlocks (c.x.rest.take k)).foldl List.erase c.σ.live ∧
    ∀ p, σj.own p → c.σ.own p ∨ Unm c.m0 p ∨ ∃ b ∈ c.pbs, InRange b.1 b.2 p

/-- The drop's return. -/
def Done [Host] (c : Call) (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧ DropPost c.rt c.S c.σ c.x c.m0 st.data

/-! ## Lists of blocks -/

theorem pointBlocks_append (l l' : List Point) :
    pointBlocks (l ++ l') = pointBlocks l ++ pointBlocks l' := by
  simp [pointBlocks, List.filter_append]

theorem pointBlocks_take_succ (l : List Point) {i : Nat} (h : i < l.length) :
    pointBlocks (l.take (i + 1)) = pointBlocks (l.take i) ++ pointBlocks [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, pointBlocks_append]

theorem pointBlocks_zero {p : Point} (h : p.cap = 0) : pointBlocks [p] = [] := by
  simp [pointBlocks, h]

theorem pointBlocks_ne {p : Point} (h : p.cap ≠ 0) : pointBlocks [p] = [(p.ptr, 24 * p.cap)] := by
  simp [pointBlocks, h]

theorem mem_foldl_erase {b : BitVec 64 × Nat} :
    ∀ {es L : List (BitVec 64 × Nat)}, b ∈ L → b ∉ es → b ∈ es.foldl List.erase L
  | [], _, h, _ => h
  | e :: es, L, h, hn => by
    simp only [List.foldl_cons]
    refine mem_foldl_erase ?_ fun h' => hn (List.mem_cons_of_mem _ h')
    exact (List.mem_erase_of_ne fun he => hn (by rw [he]; exact List.mem_cons_self)).mpr h

/-- The `point` block of output `i` is freed once: not among those of the outputs before it. -/
theorem pointBlock_fresh {c : Call} (hnd : (blocks c.x).Nodup) {i : Nat} (hi : i < c.len)
    (hcap : c.x.rest[i].cap ≠ 0) :
    (c.x.rest[i].ptr, 24 * c.x.rest[i].cap) ∈ c.pbs ∧
      (c.x.rest[i].ptr, 24 * c.x.rest[i].cap) ∉ pointBlocks (c.x.rest.take i) := by
  have hsplit : c.pbs = pointBlocks (c.x.rest.take i) ++ pointBlocks [c.x.rest[i]] ++
      pointBlocks (c.x.rest.drop (i + 1)) := by
    rw [← pointBlocks_take_succ _ hi, ← pointBlocks_append, List.take_append_drop]
  rw [pointBlocks_ne hcap] at hsplit
  have hnd' : c.pbs.Nodup := (List.nodup_append.mp hnd).1
  rw [hsplit] at hnd'
  refine ⟨by rw [hsplit]; simp, fun h => ?_⟩
  have := (List.nodup_append.mp (List.nodup_append.mp hnd').1).2.2
  exact this _ h _ List.mem_cons_self rfl

/-- The iterator's buffer is not a `point` block. -/
theorem buf_fresh {c : Call} (hnd : (blocks c.x).Nodup) (hcap : c.x.cap ≠ 0) :
    (c.x.buf, elemSize * c.x.cap) ∉ c.pbs := fun h => by
  have := (List.nodup_append.mp hnd).2.2
  exact this _ h _ (by simp [bufBlock, hcap]) rfl

/-! ## Geometry -/

namespace Entry

variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

theorem rsp_toNat : c.n ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧
    (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = (rspOf c.m0).toNat - c.n ∧
    c.base.toNat = (rspOf c.m0).toNat - 48 := by
  have h1 := he.stack.1
  have h2 := he.stack.2.1
  have hn : 48 ≤ c.n := by simp only [Call.n, dropStack]; omega
  have := (rspOf c.m0).isLt
  refine ⟨h1, h2, ?_, ?_⟩ <;> simp only [Call.base, frameSize, BitVec.toNat_sub, BitVec.toNat_ofNat] <;>
    omega

/-- A region off the stack is apart from the frame. -/
theorem apart_frame {b : BitVec 64} {n : Nat} (ho : OffStack c.m0 c.n b n) : Apart b n c.base 56 := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hS : c.n = 48 + c.S := rfl
  have hap := ho.2
  unfold Apart at hap ⊢
  rw [h3] at hap
  rw [h4]
  omega

/-- A byte below the frame or of it is off a region off the stack. -/
theorem not_stack {b : BitVec 64} {n : Nat} (ho : OffStack c.m0 c.n b n) {a : BitVec 64}
    (ha : (rspOf c.m0).toNat - c.n ≤ a.toNat ∧ a.toNat < (rspOf c.m0).toNat + 8) :
    ¬InRange b n a := fun h => by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hS : c.n = 48 + c.S := rfl
  obtain ⟨hnw, hap⟩ := ho
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [h3] at hap
  rw [inRange_iff hnw] at h
  omega

/-- A byte of the stack (below the frame, the frame, the return address) is not outer memory but
below the frame, and is data memory at the entry. -/
theorem stack_byte {a : BitVec 64}
    (ha : (rspOf c.m0).toNat - c.n ≤ a.toNat ∧ a.toNat < (rspOf c.m0).toNat + 8) :
    ¬c.σ.own a ∧ ¬Unm c.m0 a ∧ ∀ b ∈ c.pbs, ¬InRange b.1 b.2 a := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hsub : a = rspOf c.m0 - BitVec.ofNat 64 c.n + BitVec.ofNat 64 (a.toNat - ((rspOf c.m0).toNat - c.n)) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [h3]; omega), h3]
    omega
  refine ⟨fun h => ?_, fun h => ?_, fun b hb => he.not_stack (he.blk b (List.mem_append_left _ hb)).2.2 ha⟩
  · by_cases hlo : a.toNat < (rspOf c.m0).toNat
    · refine he.scr a ?_ h
      unfold scratch
      rw [inRange_iff (by rw [h3]; omega), h3]
      omega
    · refine he.retGot a (.inl ?_) h
      rw [inRange_iff (by omega)]
      omega
  · have := he.stack.2.2 (a.toNat - ((rspOf c.m0).toNat - c.n)) (by omega)
    rw [← hsub] at this
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- A region off the stack, none of the runtime's, apart from the `point` blocks, data memory:
clean. -/
theorem clean_of_off {b : BitVec 64} {n : Nat} (ho : OffStack c.m0 c.n b n)
    (hno : ∀ i < n, ¬c.σ.own (off b i)) (hpb : ∀ blk ∈ c.pbs, Apart blk.1 blk.2 b n)
    (hmap : Mapped c.m0.dmem b n) : Clean c b n := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  obtain ⟨hnw, hap⟩ := ho
  have hS : c.n = 48 + c.S := rfl
  unfold NoWrap at hnw
  refine ⟨hnw, hmap, fun i hi h => ?_⟩
  have hiN := toNat_add_ofNat b i (by omega)
  rcases h with h | h | ⟨blk, hb, h⟩
  · exact hno i hi h
  · unfold Apart at hap
    rw [h3] at hap
    rw [inRange_iff (by rw [h3]; omega), h3, hiN] at h
    omega
  · have hblk := (he.blk blk (List.mem_append_left _ hb)).2.2.1
    unfold NoWrap at hblk
    have := hpb blk hb
    unfold Apart at this
    rw [inRange_iff hblk, hiN] at h
    omega

/-- The frame is clean. -/
theorem frame_clean : Clean c c.base 56 := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hS : c.n = 48 + c.S := rfl
  refine ⟨by unfold NoWrap; omega, fun i hi => ?_, fun i hi h => ?_⟩
  · have hb : c.base + BitVec.ofNat 64 i =
        rspOf c.m0 - BitVec.ofNat 64 c.n + BitVec.ofNat 64 (c.S + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by rw [h3]; omega), h3, h4]
      omega
    rw [hb]
    exact he.stack.2.2 _ (by omega)
  · have hiN : (c.base + BitVec.ofNat 64 i).toNat = c.base.toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    obtain ⟨n1, -, n3⟩ := he.stack_byte (a := c.base + BitVec.ofNat 64 i) (by rw [hiN]; omega)
    rcases h with h | h | ⟨b, hb, h⟩
    · exact n1 h
    · rw [inRange_iff (by rw [h3]; omega), h3, hiN, h4] at h
      omega
    · exact n3 b hb h

theorem it_mapped : Mapped c.m0.dmem c.it 32 := fun i hi => by
  obtain ⟨h0, h8, h16, h24, -⟩ := he.iter
  have e : ∀ j < 8, ∀ o, i = o + j → (c.m0.dmem.get? (c.it + BitVec.ofNat 64 i)).isSome =
      (c.m0.dmem.get? (off c.it o + BitVec.ofNat 64 j)).isSome := fun j _ o h => by
    rw [addr_add, h]
  by_cases a1 : i < 8
  · exact ProverAsm.Ntt.X64.RebuildNext.UsizeAt.mapped h0 i a1
  by_cases a2 : i < 16
  · rw [e (i - 8) (by omega) 8 (by omega)]
    exact ProverAsm.Ntt.X64.RebuildNext.UsizeAt.mapped h8 _ (by omega)
  by_cases a3 : i < 24
  · rw [e (i - 16) (by omega) 16 (by omega)]
    exact ProverAsm.Ntt.X64.RebuildNext.UsizeAt.mapped h16 _ (by omega)
  · rw [e (i - 24) (by omega) 24 (by omega)]
    exact ProverAsm.Ntt.X64.RebuildNext.UsizeAt.mapped h24 _ (by omega)

theorem it_clean : Clean c c.it 32 :=
  he.clean_of_off he.itOff he.itOwn (fun b hb => (he.pap b hb).1) he.it_mapped

/-- An output's `point` header (its first 16 bytes) is off the stack. -/
theorem elem_off {i : Nat} (hi : i < c.len) : OffStack c.m0 c.n (off c.x.cur (elemSize * i)) 16 := by
  obtain ⟨hnw, hap⟩ := he.arrOff
  unfold NoWrap at hnw
  have hA : elemSize * i + 16 ≤ c.arr := by simp only [Call.arr, elemSize]; omega
  have hiN := toNat_add_ofNat c.x.cur (elemSize * i) (by omega)
  refine ⟨by unfold NoWrap; rw [hiN]; omega, ?_⟩
  unfold Apart at hap ⊢
  rw [hiN]; omega

/-- An output's `point` header (its first 16 bytes) is clean. -/
theorem elem_clean {i : Nat} (hi : i < c.len) : Clean c (off c.x.cur (elemSize * i)) 16 := by
  have hnw := he.arrOff.1
  unfold NoWrap at hnw
  have hA : elemSize * i + 16 ≤ c.arr := by simp only [Call.arr, elemSize]; omega
  have hiN := toNat_add_ofNat c.x.cur (elemSize * i) (by omega)
  have hsub : ∀ j, off c.x.cur (elemSize * i) + BitVec.ofNat 64 j =
      off c.x.cur (elemSize * i + j) := fun j => addr_add _ _ _
  obtain ⟨-, -, -, -, hel⟩ := he.iter
  have hc := (hel i hi).1
  have hp := (hel i hi).2
  refine he.clean_of_off (he.elem_off hi)
    (fun j hj => by
      show ¬c.σ.own (off c.x.cur (elemSize * i) + BitVec.ofNat 64 j)
      rw [hsub j]; exact he.arrOwn _ (by omega))
    (fun b hb => by
      have := (he.pap b hb).2
      unfold Apart at this ⊢
      rw [hiN]; omega)
    (fun j hj => by
      by_cases h8 : j < 8
      · exact ProverAsm.Ntt.X64.RebuildNext.UsizeAt.mapped hc j h8
      · have := ProverAsm.Ntt.X64.RebuildNext.UsizeAt.mapped hp (j - 8) (by omega)
        rw [addr_add, show elemSize * i + 8 + (j - 8) = elemSize * i + j by omega] at this
        rw [hsub]; exact this)

theorem got_clean : Clean c (gotAddr "free") 8 := by
  obtain ⟨hb, hnw, hap, hareas⟩ := he.got.1 "free" (by simp)
  refine he.clean_of_off ⟨hnw, hap⟩ (fun i hi h => he.retGot _ (.inr (inRange_of_lt _ hi)) h)
    (fun b hbm => ProverAsm.Ntt.X64.RebuildNext.Apart.symm' (hareas b (by simp [hbm])))
    fun i hi => ?_
  rw [hb i (by simpa only [Int.toBytes_length] using hi)]
  rfl

theorem it_got : Apart c.it 32 (gotAddr "free") 8 :=
  ProverAsm.Ntt.X64.RebuildNext.Apart.symm' ((he.got.1 "free" (by simp)).2.2.2 (c.it, 32) (by simp))

theorem got_frame : Apart (gotAddr "free") 8 c.base 56 :=
  he.apart_frame ⟨(he.got.1 "free" (by simp)).2.1, (he.got.1 "free" (by simp)).2.2.1⟩

theorem elem_frame {i : Nat} (hi : i < c.len) : Apart (off c.x.cur (elemSize * i)) 16 c.base 56 :=
  he.apart_frame (he.elem_off hi)

end Entry

/-- A byte of a clean region is neither outer memory nor, for any `σj` as `St` has it, the
runtime's. -/
theorem Clean.not_own {c : Call} {b : BitVec 64} {n : Nat} (hc : Clean c b n) {i : Nat} (hi : i < n)
    {σj : RtState}
    (hown : ∀ p, σj.own p → c.σ.own p ∨ Unm c.m0 p ∨ ∃ b ∈ c.pbs, InRange b.1 b.2 p) :
    ¬σj.own (b + BitVec.ofNat 64 i) := fun h => by
  rcases hown _ h with h | h | h
  · exact hc.2.2 i hi (.inl h)
  · have := hc.2.1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this
  · exact hc.2.2 i hi (.inr (.inr h))

/-- **`St` survives writes to clean bytes.** -/
theorem St.keep {c : Call} {k : Nat} {d d' : MachineData}
    (h : St c k d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ a, R a → ∃ b n i, Clean c b n ∧ i < n ∧ a = b + BitVec.ofNat 64 i) : St c k d' := by
  obtain ⟨σj, hinv, hla, hlive, hown⟩ := h
  refine ⟨σj, c.rt.inv_frame σj _ _ hinv fun p hp => hs p fun hr => ?_, hla, hlive, hown⟩
  obtain ⟨b, n, i, hc, hi, rfl⟩ := hR p hr
  exact hc.not_own hi hown hp

/-- A byte of the frame's region is a byte of a clean region. -/
theorem frame_byte [Kraken.Labels] {c : Call} (he : Entry c) {a : BitVec 64} {lo hi : Nat}
    (hhi : hi ≤ 56) (h1 : c.base.toNat + lo ≤ a.toNat) (h2 : a.toNat < c.base.toNat + hi) :
    ∃ b n i, Clean c b n ∧ i < n ∧ a = b + BitVec.ofNat 64 i := by
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := c.base) (a := a) (n := 56) (by omega) (by omega)
  exact ⟨_, _, i, he.frame_clean, hi, rfl⟩

end

end ProverAsm.Whir.X64.DropDeferred
