module

public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Bits
public import ProverX64V3Clmul.BitFold.Claim
public import ProverAsm.Model.KeccakGkr.Open.Model
public import ProverAsm.Runtime.LibcWitness.Pool
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `step_sums`' folds: a claim, its bytes and its frame

`step_sums::<K>` is in the program for `K = 1` and `K = 2`, each with its own copy of the claim's code: `OpenStepSumsClosure0` (this folder) and
`OpenStepSumsClosure02` (`OpenFolds2`). What does not depend on the copy is here and in `Row.lean`, `Blocks.lean`, `Claims.lean`, for any `K`.

- `Lay`, `Lay.In`: the job's memory: the closure, the groups of slots, the weights and the output, `56` bytes a group.
- `Ctx`, `Ctx.Ok`: one claim on the groups `start` to `stop`, and what its entry gives. `Ctx.w` is the claim as `SlotSlices`' windows (`Wins`) read
  it: only the runtime, the stack, the entry and the byte sets of that structure count there.
- `Fm`: the memory that the body keeps, with the words `l` of the frame; `Fm.walk` and `Fm.back`: after a walk, and after a call of the allocator.
- `At`: the body at a directive.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFolds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.SlotSlices (WinOk Wins RegOk wenv ldW ld at0 ptr0 lim_at add_off apart_of_off)
open ProverX64V3Clmul.BitFold (newStack)
open LeanVM.Parameters (E)

@[expose] public section

/-- Byte `o` of an element's 24. -/
def eB (a : E) (o : Nat) : UInt8 := a.toBytes.getD o 0

/-- **The job's memory**: the closure's data word `e`, the closure (the output's word `bp`, and `f`: the groups' `Vec` and the weights' `K` slices at `wa`),
the groups `gs`, each with its window below `K` and its slots at `sps`, the weights `wt k` of window `k` at `wp k`, and the output `buf`. -/
structure Lay (K : Nat) where
  e : BitVec 64
  clo : BitVec 64
  bp : BitVec 64
  f : BitVec 64
  gv : BitVec 64
  gp : BitVec 64
  wa : BitVec 64
  wp : Nat → BitVec 64
  buf : BitVec 64
  gs : List (Nat × List Nat)
  sps : List (BitVec 64)
  wt : Nat → Array E

namespace Lay
variable {K : Nat} (y : Lay K)

/-- The words: an object, an offset, the word's value. -/
def ws : List (BitVec 64 × Nat × Nat) :=
  [(y.e, 0, y.clo.toNat), (y.clo, 0, y.bp.toNat), (y.clo, 8, y.f.toNat), (y.bp, 0, y.buf.toNat), (y.f, 0, y.gv.toNat), (y.f, 8, y.wa.toNat),
    (y.gv, 8, y.gp.toNat), (y.gv, 16, y.gs.length)]

/-- The objects of the words. -/
def objs : List (BitVec 64 × Nat) := [(y.e, 8), (y.clo, 16), (y.bp, 8), (y.f, 16), (y.gv, 24)]

/-- Group `t`'s window, and where its slice is. -/
def win (t : Nat) : Nat := (y.gs.getD t (0, [])).1
def sa (t : Nat) : BitVec 64 := y.wa + BitVec.ofNat 64 (16 * y.win t)

/-- Group `t`'s slots, and where they are. -/
def sl (t : Nat) : List Nat := (y.gs.getD t (0, [])).2
def sp (t : Nat) : BitVec 64 := y.sps.getD t 0

/-- Slot `c` of group `t`. -/
def slot (t c : Nat) : Nat := (y.sl t).getD c 0

/-- The place of group `t` in the groups' buffer, and of its `BitFold` in the output. -/
def ent (t : Nat) : BitVec 64 := y.gp + BitVec.ofNat 64 (24 * t)
def outA (t : Nat) : BitVec 64 := y.buf + BitVec.ofNat 64 (56 * t)

/-- Group `t`'s row: the 64 weights of each of its slots. -/
def row (t : Nat) : Array E := ProverAsm.Model.KeccakGkr.groupRow (y.wt (y.win t)) (y.sl t)

/-- Element `i` of the row, and its place among the weights. -/
def el (t i : Nat) : E := (y.wt (y.win t)).getD (64 * y.slot t (i / 64) + i % 64) 0
def elA (t i : Nat) : BitVec 64 := y.wp (y.win t) + BitVec.ofNat 64 (24 * (64 * y.slot t (i / 64) + i % 64))

/-- **The job's memory in `d`**, all of it among the bytes `R`. The groups are `step_groups`': each of a window below `K`, and
with 1, 2, 4 or 8 slots, all of them among the window's weights. -/
structure In (R : BitVec 64 → Prop) (d : DataMem) : Prop where
  words : ∀ p ∈ y.ws, WordAt d (p.1 + BitVec.ofNat 64 p.2.1) 8 p.2.2
  obj : ∀ r ∈ y.objs, NoWrap r.1 r.2 ∧ ∀ i < r.2, R (r.1 + BitVec.ofNat 64 i)
  map : ∀ r ∈ y.objs, Mapped d r.1 r.2
  ent : ∀ t < y.gs.length, WordAt d (y.ent t + BitVec.ofNat 64 0) 8 (y.win t) ∧ WordAt d (y.ent t + BitVec.ofNat 64 8) 8 (y.sp t).toNat ∧
    WordAt d (y.ent t + BitVec.ofNat 64 16) 8 (y.sl t).length ∧ NoWrap (y.ent t) 24 ∧ ∀ i < 24, R (y.ent t + BitVec.ofNat 64 i)
  entMap : ∀ t < y.gs.length, Mapped d (y.ent t) 24
  count : ∀ t < y.gs.length, (y.sl t).length ∈ [1, 2, 4, 8]
  win : ∀ t < y.gs.length, y.win t < K
  slices : NoWrap y.wa (16 * K) ∧ ∀ k < K, (WordAt d (y.wa + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 0) 8 (y.wp k).toNat ∧
    WordAt d (y.wa + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8) 8 (y.wt k).size) ∧ ∀ i < 16, R (y.wa + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 i)
  slots : ∀ t < y.gs.length, NoWrap (y.sp t) (8 * (y.sl t).length) ∧ ∀ c < (y.sl t).length, WordAt d (y.sp t + BitVec.ofNat 64 (8 * c)) 8 (y.slot t c) ∧
    ∀ i < 8, R (y.sp t + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 i)
  fit : ∀ t < y.gs.length, ∀ c < (y.sl t).length, 64 * y.slot t c + 64 ≤ (y.wt (y.win t)).size
  wt : ∀ k < K, NoWrap (y.wp k) (24 * (y.wt k).size) ∧ ∀ i < (y.wt k).size, ∀ o < 24, d.get? (y.wp k + BitVec.ofNat 64 (24 * i + o)) = some (eB ((y.wt k).getD i 0) o) ∧
    R (y.wp k + BitVec.ofNat 64 (24 * i + o))

theorem In.ne {y : Lay K} {R : BitVec 64 → Prop} {d : DataMem} (h : y.In R d) {t : Nat} (ht : t < y.gs.length) : 0 < (y.sl t).length ∧ (y.sl t).length ≤ 8 := by
  have := h.count t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  omega

end Lay

/-- One claim of the job, entered at `m0`, on the groups `start` to `stop`. -/
structure Ctx (K : Nat) where
  y : Lay K
  rt : Runtime
  S : Nat
  S' : Nat
  m0 : MachineData
  tb : BitVec 64
  start : Nat
  stop : Nat
  R : BitVec 64 → Prop
  W : BitVec 64 → Prop
  stp : MachineState → Prop

namespace Ctx
variable {K : Nat} (x : Ctx K)

/-- The claim for `SlotSlices`' windows. -/
def w : SlotSlices.Ctx := ⟨x.rt, x.S, x.S', x.m0, x.tb, 0, x.start, x.stop, 0, 0, x.R, x.W, 0, 0, 0, 0, 0, 0, 0, 0, 0, x.stp⟩

/-- The frame's base: where a call from the body puts its return address. -/
def B : BitVec 64 := rspOf x.m0 - BitVec.ofNat 64 208

/-- The frame's words that the whole body keeps: the place of `handle_error`'s arguments, the closure, the claim's end, the saved registers.
The two copies of the code have the closure and the claim's end at their own places. -/
def base : List (Nat × BitVec 64) :=
  [(16, x.B + BitVec.ofNat 64 32), (56 - 8 * K, x.y.clo), (64 - 8 * K, BitVec.ofNat 64 x.stop), (160, reg x.m0 .rbx), (168, reg x.m0 .r12), (176, reg x.m0 .r13),
    (184, reg x.m0 .r14), (192, reg x.m0 .r15), (200, reg x.m0 .rbp)]

section
variable [Kraken.Labels]

/-- What the claim only reads. -/
def Fix (q : BitVec 64) : Prop := x.R q ∨ HeapGot q

end

/-- The claim's walk from `st` with the blocks `bs` and `n` segment ends before its last. -/
def Go [Host] (End : List (BitVec 64 × Nat) → MachineState → Prop) (n : Nat) (bs : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  AllocGo x.rt x.S x.tb x.R x.W x.m0 (fun _ _ ↦ True) x.stp End n bs st

end Ctx

/-- **What the claim's entry gives.** -/
structure Ctx.Ok {K : Nat} [Kraken.Labels] (x : Ctx K) : Prop where
  stack : StackOk x.m0 x.S
  room : 216 + newStack x.S' ≤ x.S
  budget : x.rt.budget ≤ x.S'
  df : x.m0.df = false
  align : (rspOf x.m0).toNat % 16 = 8
  rdi : reg x.m0 .rdi = x.y.e
  rsi : (reg x.m0 .rsi).toNat = x.start
  rdx : (reg x.m0 .rdx).toNat = x.stop
  lt : x.start < x.stop
  le : x.stop ≤ x.y.gs.length
  lay : x.y.In x.R x.m0.dmem
  got : GotSeen x.m0 x.S
  fix : ∀ q, x.Fix q → ¬ scratchRet x.m0 x.S q ∧ ¬ x.W q
  wstk : ∀ q, x.W q → ¬ scratchRet x.m0 x.S q
  outNw : NoWrap x.y.buf (56 * x.y.gs.length)
  out : ∀ t, x.start ≤ t → t < x.stop → Mapped x.m0.dmem (x.y.outA t) 56 ∧ ∀ i < 56, x.W (x.y.outA t + BitVec.ofNat 64 i)

/-- **The memory that the body keeps**: the claim's stack is data memory, the bytes that the claim only reads and the return address are as at the
entry, and the frame has its words, `l` those that the place in the body adds. -/
structure Fm {K : Nat} [Kraken.Labels] (x : Ctx K) (l : List (Nat × BitVec 64)) (d : DataMem) : Prop where
  stk : ∀ q, scratchRet x.m0 x.S q → (d.get? q).isSome
  fix : ∀ q, x.Fix q → d.get? q = x.m0.dmem.get? q
  ret : ∀ i < 8, d.get? (x.B + BitVec.ofNat 64 (208 + i)) = x.m0.dmem.get? (x.B + BitVec.ofNat 64 (208 + i))
  words : ∀ p ∈ x.base ++ l, WordAt d (x.B + BitVec.ofNat 64 p.1) 8 p.2.toNat

/-- The body at directive `i`. -/
structure At {K : Nat} [Host] (x : Ctx K) (k i : Nat) (l : List (Nat × BitVec 64)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = x.B + 8#64
  df : st.data.df = false
  mem : Fm x l st.data.dmem

/-- The places in the frame of the words `l` and of the return address are outside `lim`. -/
def avoid (lim : List (Nat × Nat × Nat)) (l : List (Nat × BitVec 64)) : Bool :=
  (l.all fun p ↦ decide (p.1 + 8 ≤ 216)) && lim.all fun q ↦ q.1 != 0 || decide (q.2.2 ≤ 208) && l.all fun p ↦ decide (q.2.2 ≤ p.1) || decide (p.1 + 8 ≤ q.2.1)

end

public section

section
variable {K : Nat} [Kraken.Labels] {x : Ctx K}

namespace Ctx.Ok
variable (hx : x.Ok)
include hx

theorem B_toNat : x.B.toNat = (rspOf x.m0).toNat - 208 ∧ x.S ≤ (rspOf x.m0).toNat ∧ (rspOf x.m0).toNat + 8 ≤ 2 ^ 64 ∧ 216 + 6560 + x.S' ≤ x.S := by
  obtain ⟨h1, h2, -⟩ := hx.stack
  have h3 := hx.room
  have hr := (rspOf x.m0).isLt
  unfold newStack BitFold.newFrame at h3
  refine ⟨?_, h1, h2, by omega⟩
  unfold Ctx.B
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem stk_iff {q : BitVec 64} : scratchRet x.m0 x.S q ↔ (rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (rspOf x.m0).toNat + 8 := by
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  have lo : (rspOf x.m0 - BitVec.ofNat 64 x.S).toNat = (rspOf x.m0).toNat - x.S := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold scratchRet
  rw [Sym.inRange_iff (by rw [lo]; omega), lo]
  omega

theorem fr_nw : NoWrap x.B 216 := by
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  unfold NoWrap
  omega

theorem fr_at {i : Nat} (hi : i < 216) : (x.B + BitVec.ofNat 64 i).toNat = x.B.toNat + i := by
  have := hx.fr_nw
  unfold NoWrap at this
  exact Sym.toNat_add_ofNat _ _ (by omega)

theorem fr_stk {i : Nat} (hi : i < 216) : scratchRet x.m0 x.S (x.B + BitVec.ofNat 64 i) := by
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  rw [hx.stk_iff, hx.fr_at hi]
  omega

theorem fr_in {q : BitVec 64} (h : InRange x.B 216 q) : ∃ i < 216, q = x.B + BitVec.ofNat 64 i := by
  have h := (Sym.inRange_iff hx.fr_nw).1 h
  exact addr_of_range h.1 h.2

/-- A callee's stack, `n` bytes below the frame. -/
theorem low {m : MachineData} (h : rspOf m = x.B) {n : Nat} (hn : 216 + n ≤ x.S) {q : BitVec 64} (hq : scratchRet m n q) :
    scratchRet x.m0 x.S q ∧ (scratch m n q → ∀ i < 216, q ≠ x.B + BitVec.ofNat 64 i) := by
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  have lo : (rspOf m - BitVec.ofNat 64 n).toNat = x.B.toNat - n := by rw [h, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold scratchRet at hq
  rw [Sym.inRange_iff (by omega), lo] at hq
  refine ⟨by rw [hx.stk_iff]; omega, fun hs i hi e' ↦ ?_⟩
  unfold scratch at hs
  rw [Sym.inRange_iff (by omega), lo, e', hx.fr_at hi] at hs
  omega

theorem stackOk {m : MachineData} (h : rspOf m = x.B) {n : Nat} (hn : 216 + n ≤ x.S) (hm : ∀ q, scratchRet x.m0 x.S q → (m.dmem.get? q).isSome) : StackOk m n := by
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  exact ⟨by rw [h]; omega, by rw [h]; omega, fun i hi ↦ hm _ (hx.low h hn (inRange_ofNat hi (by omega))).1⟩

/-- The calling rule at a call from the frame's base. -/
theorem rule {m : MachineData} (h : rspOf m = x.B) (hd : m.df = false) : CallRule m := by
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  have h4 := hx.align
  exact .of (by rw [h]; omega) hd

theorem heapCall {st : MachineState} (h : rspOf st.data = x.B) (hdf : CallRule st.data)
    (hm : ∀ q, scratchRet x.m0 x.S q → (st.data.dmem.get? q).isSome) : HeapCall x.rt x.S x.S' x.m0 st := by
  obtain ⟨-, -, -, h3⟩ := hx.B_toNat
  exact ⟨hx.budget, hx.stackOk h (by omega) hm, fun q hq ↦ (hx.low h (by omega) hq).1, hdf⟩

end Ctx.Ok

/-! ## The memory that stays -/

/-- **`Fm` across a change** that leaves the kept words, the return address and the bytes that the claim only reads. -/
theorem Fm.step {l l' : List (Nat × BitVec 64)} {d d' : DataMem} (h : Fm x l d) (hk : ∀ q, scratchRet x.m0 x.S q → (d.get? q).isSome → (d'.get? q).isSome)
    (hs : ∀ q, x.Fix q → d'.get? q = d.get? q) (hl : ∀ p ∈ l', p ∈ l)
    (hf : ∀ i, (208 ≤ i ∧ i < 216 ∨ ∃ p ∈ x.base ++ l', p.1 ≤ i ∧ i < p.1 + 8) → d'.get? (x.B + BitVec.ofNat 64 i) = d.get? (x.B + BitVec.ofNat 64 i)) :
    Fm x l' d' :=
  ⟨fun q hq ↦ hk q hq (h.stk q hq), fun q hq ↦ (hs q hq).trans (h.fix q hq), fun i hi ↦ (hf _ (.inl (by omega))).trans (h.ret i hi), fun p hp ↦
    (h.words p (List.mem_append.2 ((List.mem_append.1 hp).imp_right (hl p)))).of_agree fun i hi ↦ by
      rw [add_off]; exact hf _ (.inr ⟨p, hp, by omega, by omega⟩)⟩

/-- One more word of the frame. -/
theorem Fm.cons {l : List (Nat × BitVec 64)} {d : DataMem} {o : Nat} {v : BitVec 64} (h : Fm x l d) (hw : WordAt d (x.B + BitVec.ofNat 64 o) 8 v.toNat) :
    Fm x ((o, v) :: l) d :=
  ⟨h.stk, h.fix, h.ret, fun p hp ↦ by
    rcases List.mem_append.1 hp with hp | hp
    · exact h.words p (List.mem_append_left _ hp)
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hw
      · exact h.words p (List.mem_append_right _ hp)⟩

theorem Fm.sub {l l' : List (Nat × BitVec 64)} {d : DataMem} (h : Fm x l d) (hl : ∀ p ∈ l', p ∈ l) : Fm x l' d :=
  h.step (fun _ _ h ↦ h) (fun _ _ ↦ rfl) hl fun _ _ ↦ rfl

theorem Fm.map (hx : x.Ok) {l : List (Nat × BitVec 64)} {d : DataMem} (h : Fm x l d) : Mapped d x.B 216 := fun _ hi ↦ h.stk _ (hx.fr_stk hi)

/-- **`Fm` after a call of the allocator.** -/
theorem Fm.back (hx : x.Ok) {l : List (Nat × BitVec 64)} (hl : ∀ p ∈ l, p.1 + 8 ≤ 216) {st st' : MachineState} {bs : List (BitVec 64 × Nat)} (h : Fm x l st.data.dmem)
    (hrsp : rspOf st.data = x.B) (hc : CallBack x.S x.S' x.R x.W x.m0 bs (fun _ ↦ False) st st') : Fm x l st'.data.dmem := by
  obtain ⟨-, -, -, h3⟩ := hx.B_toNat
  refine h.step (fun q hq ↦ hc.mapped q (.inr (.inr (.inl hq)))) (fun q hq ↦ ?_) (fun _ h ↦ h) fun i hi ↦ ?_
  · exact hc.mem q (hq.elim .inl fun h ↦ .inr (.inr (.inr (.inl h)))) (fun hs ↦ (hx.fix q hq).1 (hx.low hrsp (by omega) (LibcWitness.scratch_scratchRet hs)).1) id
  · have hi' : i < 216 := by
      rcases hi with hi | ⟨p, hp, h1, h2⟩
      · exact hi.2
      · have : p.1 + 8 ≤ 216 := by
          rcases List.mem_append.1 hp with hp | hp
          · simp only [Ctx.base, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
          · exact hl p hp
        omega
    exact hc.mem _ (.inr (.inr (.inl (hx.fr_stk hi')))) (fun hs ↦ (hx.low hrsp (by omega) (LibcWitness.scratch_scratchRet hs)).2 hs i hi' rfl) id

/-- A region that the claim only reads. -/
theorem Ctx.Ok.fixR (hx : x.Ok) {d : DataMem} {l : List (Nat × BitVec 64)} (h : Fm x l d) {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hm : Mapped x.m0.dmem a n) (hw : NoWrap a n) (hr : ∀ i < n, x.Fix (a + BitVec.ofNat 64 i)) : RegOk x.w bs d (a, n) where
  pos := hn
  mapped i hi := by rw [h.fix _ (hr i hi)]; exact hm i hi
  noWrap := hw
  rd i hi := (hr i hi).elim .inl fun h ↦ .inr (.inr (.inr (.inl h)))
  off i hi := (hx.fix _ (hr i hi)).1

theorem Ctx.Ok.gotR (hx : x.Ok) {d : DataMem} {l : List (Nat × BitVec 64)} (h : Fm x l d) {bs : List (BitVec 64 × Nat)} {g : Label} (hl : g ∈ runtimeSyms)
    (hne : g ≠ "__tls_get_addr") : RegOk x.w bs d (gotAddr g, 8) ∧ WordAt d (gotAddr g + BitVec.ofNat 64 0) 8 (Kraken.label! g).toBitVec.toNat := by
  obtain ⟨h1, h2⟩ := hx.got.1 g hl
  have h3 : ∀ i < 8, x.Fix (gotAddr g + BitVec.ofNat 64 i) := fun i hi ↦ .inr ⟨g, hl, hne, inRange_ofNat hi (by decide)⟩
  exact ⟨hx.fixR h (by decide) h1.1 h2 h3, at0 (h1.of_agree fun i hi ↦ h.fix _ (h3 i hi))⟩

/-- An object of the job. -/
theorem Ctx.Ok.objR (hx : x.Ok) {d : DataMem} {l : List (Nat × BitVec 64)} (h : Fm x l d) {bs : List (BitVec 64 × Nat)} {r : BitVec 64 × Nat} (hr : r ∈ x.y.objs) :
    RegOk x.w bs d r := by
  obtain ⟨h1, h2⟩ := hx.lay.obj r hr
  have hm : Mapped x.m0.dmem r.1 r.2 := hx.lay.map r hr
  refine hx.fixR h ?_ hm h1 fun i hi ↦ .inl (h2 i hi)
  simp only [Lay.objs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Nat.succ_pos _

/-- The slice of group `t`'s window, and its two words. -/
theorem Ctx.Ok.saR (hx : x.Ok) {d : DataMem} {l : List (Nat × BitVec 64)} (h : Fm x l d) {bs : List (BitVec 64 × Nat)} {t : Nat} (ht : t < x.y.gs.length) :
    RegOk x.w bs d (x.y.sa t, 16) ∧ WordAt d (x.y.sa t + BitVec.ofNat 64 0) 8 (x.y.wp (x.y.win t)).toNat ∧
      WordAt d (x.y.sa t + BitVec.ofNat 64 8) 8 (x.y.wt (x.y.win t)).size := by
  have hw := hx.lay.win t ht
  obtain ⟨h1, h2⟩ := hx.lay.slices
  obtain ⟨⟨h3, h4⟩, h5⟩ := h2 _ hw
  have hf : ∀ i < 16, x.Fix (x.y.sa t + BitVec.ofNat 64 i) := fun i hi ↦ .inl (h5 i hi)
  have hm : Mapped x.m0.dmem (x.y.sa t) 16 := fun i hi ↦ by
    by_cases h8 : i < 8
    · have := h3.1 i h8
      rwa [add_off, Nat.zero_add] at this
    · have := h4.1 (i - 8) (by omega)
      rwa [add_off, show 8 + (i - 8) = i by omega] at this
  refine ⟨hx.fixR h (by decide) hm ?_ hf, h3.of_agree fun i hi ↦ ?_, h4.of_agree fun i hi ↦ ?_⟩
  · unfold NoWrap at *
    unfold Lay.sa
    rw [Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [add_off]; exact h.fix _ (hf _ (by omega))
  · rw [add_off]; exact h.fix _ (hf _ (by omega))

/-- A word of the job. -/
theorem Ctx.Ok.word (hx : x.Ok) {d : DataMem} {l : List (Nat × BitVec 64)} (h : Fm x l d) {a : BitVec 64} {o v n : Nat} (hp : (a, o, v) ∈ x.y.ws)
    (hr : (a, n) ∈ x.y.objs) (ho : o + 8 ≤ n) : WordAt d (a + BitVec.ofNat 64 o) 8 v :=
  (hx.lay.words _ hp).of_agree fun i hi ↦ h.fix _ (.inl (by rw [add_off]; exact (hx.lay.obj _ hr).2 _ (by show o + i < n; omega)))

end

section
variable {K : Nat} [Host] {k : Nat} {x : Ctx K} {bs : List (BitVec 64 × Nat)}

/-- **The windows of a walk**: the frame, then regions that are only read or the claim's to write. -/
theorem winsAt (hx : x.Ok) {d : DataMem} (h : Mapped d x.B 216) {rs : List (BitVec 64 × Nat)} {ro : List Nat} (hr : ∀ r ∈ rs, RegOk x.w bs d r)
    (hro : ∀ i r, rs[i]? = some r → i + 1 ∈ ro ∨ ((∀ j < r.2, AllocWr x.S x.W x.m0 bs (r.1 + BitVec.ofNat 64 j)) ∧
      ∀ j r', j ≠ i → rs[j]? = some r' → Apart r.1 r.2 r'.1 r'.2)) : Wins x.w bs d ((x.B, 216) :: rs) ro := by
  have hf : ∀ r ∈ rs, Apart x.B 216 r.1 r.2 := fun r h' ↦ Classical.byContradiction fun hn ↦ by
    obtain ⟨a, h1, h2, h3⟩ := common_of_not_apart (by decide) (hr r h').pos hn
    obtain ⟨j, hj, rfl⟩ := addr_of_range h2 h3
    obtain ⟨i, hi, e⟩ := addr_of_range h1.1 h1.2
    exact (hr r h').off j hj (e ▸ hx.fr_stk hi)
  refine ⟨fun r h' ↦ ?_, fun i r hi ↦ ?_⟩
  · rcases List.mem_cons.1 h' with rfl | h'
    · exact ⟨h, hx.fr_nw, fun i hi ↦ .inr (.inr (.inl (hx.fr_stk hi)))⟩
    · exact ⟨(hr r h').mapped, (hr r h').noWrap, (hr r h').rd⟩
  · cases i with
    | zero =>
      cases hi
      refine .inr ⟨fun j hj ↦ .inr (.inl (hx.fr_stk hj)), fun j r' hj hr' ↦ ?_⟩
      cases j with
      | zero => exact absurd rfl hj
      | succ j => exact hf _ (List.mem_of_getElem? (i := j) hr')
    | succ i =>
      refine (hro i r hi).imp_right fun ⟨h1, h2⟩ ↦ ⟨h1, fun j r' hj hr' ↦ ?_⟩
      cases j with
      | zero => cases hr'; exact (hf _ (List.mem_of_getElem? (i := i) hi)).symm
      | succ j => exact h2 j r' (fun e ↦ hj (by omega)) hr'

/-- The windows of a walk of the body. -/
theorem wins (hx : x.Ok) {d : DataMem} {l : List (Nat × BitVec 64)} (h : Fm x l d) {rs : List (BitVec 64 × Nat)} {ro : List Nat} (hr : ∀ r ∈ rs, RegOk x.w bs d r)
    (hro : ∀ i r, rs[i]? = some r → i + 1 ∈ ro ∨ ((∀ j < r.2, AllocWr x.S x.W x.m0 bs (r.1 + BitVec.ofNat 64 j)) ∧
      ∀ j r', j ≠ i → rs[j]? = some r' → Apart r.1 r.2 r'.1 r'.2)) : Wins x.w bs d ((x.B, 216) :: rs) ro :=
  winsAt hx (h.map hx) hr hro

/-- The windows of a walk that writes only the frame. -/
theorem winsRo (hx : x.Ok) {d : DataMem} {l : List (Nat × BitVec 64)} (h : Fm x l d) {rs : List (BitVec 64 × Nat)} (hr : ∀ r ∈ rs, RegOk x.w bs d r)
    {ro : List Nat} (hro : ro = List.range' 1 rs.length) : Wins x.w bs d ((x.B, 216) :: rs) ro := by
  subst hro
  refine wins hx h hr fun i r hi ↦ .inl ?_
  have := (List.getElem?_eq_some_iff.mp hi).1
  simp only [List.mem_range'_1]
  omega

/-- A walk keeps a byte that is not where it may write. -/
theorem Wins.byte {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (h : Wins x.w bs m.dmem rs ro) {S : SState}
    (hm : Match (wenv m rs ro ret) S m') {lim : List (Nat × Nat × Nat)} (hl : writesWithin S lim = true) {q : BitVec 64}
    (hq : ∀ p ∈ lim, ∀ b n, rs[p.1]? = some (b, n) → ∀ i, p.2.1 ≤ i → i < p.2.2 → q ≠ b + BitVec.ofNat 64 i) : m'.dmem.get? q = m.dmem.get? q :=
  hm.sameOutside_within h.wf hl q fun ha ↦ by
    obtain ⟨p, hp, b, n, hg, i, h1, h2, e⟩ := lim_at ha
    exact hq p hp b n hg i h1 h2 e

/-- **`Fm` after a walk**: it keeps the words `l'`, and its other writes are off the stack and off what the claim only reads. -/
theorem Fm.walk (hx : x.Ok) {l l' : List (Nat × BitVec 64)} {m m' : MachineData} (h : Fm x l m.dmem) {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64}
    (hw : Wins x.w bs m.dmem ((x.B, 216) :: rs) ro) {S : SState} (hm : Match (wenv m ((x.B, 216) :: rs) ro ret) S m') {lim : List (Nat × Nat × Nat)}
    (hl : writesWithin S lim = true) (hsub : ∀ p ∈ l', p ∈ l) (hav : avoid lim (x.base ++ l') = true)
    (hoth : ∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, ((x.B, 216) :: rs)[p.1]? = some (b, n) → ∀ i < p.2.2, ¬ x.Fix (b + BitVec.ofNat 64 i) ∧
      ¬ scratchRet x.m0 x.S (b + BitVec.ofNat 64 i)) : Fm x l' m'.dmem := by
  obtain ⟨h216, hav⟩ := Bool.and_eq_true_iff.1 hav
  have h216 : ∀ q ∈ x.base ++ l', q.1 + 8 ≤ 216 := fun q hq ↦ of_decide_eq_true (List.all_eq_true.1 h216 q hq)
  have hav : ∀ p ∈ lim, p.1 = 0 → p.2.2 ≤ 208 ∧ ∀ q ∈ x.base ++ l', p.2.2 ≤ q.1 ∨ q.1 + 8 ≤ p.2.1 := fun p hp e ↦ by
    have := List.all_eq_true.1 hav p hp
    simp only [e, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at this
    exact this
  refine h.step (fun q _ ↦ hm.kept_ro hw.wf q) (fun q hq ↦ Wins.byte hw hm hl fun p hp b n hg i _ h2 e ↦ ?_) hsub fun i hi ↦ Wins.byte hw hm hl fun p hp b n hg j h1 h2 e ↦ ?_
  · by_cases h0 : p.1 = 0
    · rw [h0] at hg
      cases hg
      exact (hx.fix q hq).1 (e ▸ hx.fr_stk (by have := (hav p hp h0).1; omega))
    · exact (hoth p hp h0 b n hg i h2).1 (e ▸ hq)
  · by_cases h0 : p.1 = 0
    · rw [h0] at hg
      cases hg
      obtain ⟨a1, a2⟩ := hav p hp h0
      have hi' : i < 216 ∧ (208 ≤ i ∨ i < p.2.1 ∨ p.2.2 ≤ i) := by
        rcases hi with hi | ⟨q, hq, h3, h4⟩
        · exact ⟨hi.2, .inl hi.1⟩
        · have := a2 q hq
          have := h216 q hq
          omega
      have e1 := hx.fr_at hi'.1
      rw [e, hx.fr_at (by omega)] at e1
      omega
    · refine (hoth p hp h0 b n hg j h2).2 (e ▸ hx.fr_stk ?_)
      rcases hi with hi | ⟨q, hq, h3, h4⟩
      · exact hi.2
      · have := h216 q hq
        omega

theorem frame_known {m : MachineData} (h : rspOf m = x.B + 8#64) {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} :
    m.regs.get64 .rsp = (Sym.ptr 0 8).eval (wenv m ((x.B, 216) :: rs) ro ret) := h

/-- A frame word that the walk loads. -/
theorem Fm.load {l : List (Nat × BitVec 64)} {m : MachineData} (h : Fm x l m.dmem) {o : Nat} {v : BitVec 64} (hp : (o, v) ∈ x.base ++ l) {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {ret : BitVec 64} : (Sym.load 0 o 8).eval (wenv m ((x.B, 216) :: rs) ro ret) = v := by
  have w : WordAt m.dmem (x.B + BitVec.ofNat 64 o) 8 v.toNat := h.words (o, v) hp
  exact ldW (env := wenv m ((x.B, 216) :: rs) ro ret) (r := 0) (b := x.B) rfl w

/-- A frame word that the walk stores. -/
theorem stored {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {S : SState}
    (hm : Match (wenv m ((x.B, 216) :: rs) ro ret) S m') {o : Nat} {v : Sym} {a : BitVec 64} (ho : o + 8 ≤ 216) (hf : ∀ i < 8, findWrite 0 (o + i) S.mem = some (v, i))
    (e : v.eval (wenv m ((x.B, 216) :: rs) ro ret) = a) : WordAt m'.dmem (x.B + BitVec.ofNat 64 o) 8 a.toNat :=
  LibcWitness.wordAt_of_write hm (r := 0) (b := x.B) (sz := 216) rfl ho hf (by rw [e]; exact Nat.mod_eq_of_lt (by have := a.isLt; simpa using this))

/-! ## Segments -/

variable {End : List (BitVec 64 × Nat) → MachineState → Prop} {n : Nat} {st : MachineState}

/-- A run inside a segment, then the rest of the claim. -/
theorem go_run (h : Eventually (x.w.tr bs) (fun s ↦ x.stp s ∨ x.Go End n bs s) st) : x.Go End n bs st :=
  AllocGo.run ((run_kept h).monoR fun _ ⟨h1, h2⟩ ↦ h1.imp_right fun h1 ↦ ⟨h2, h1⟩)

/-- A run to a segment's end, then the rest of the claim from each state that the call allows. -/
theorem go_call (h : Eventually (x.w.tr bs) (fun s ↦ x.stp s ∨ AllocCall x.rt x.S x.tb x.R x.W x.m0 bs s fun bs' s' ↦ x.Go End n bs' s') st) :
    x.Go End (n + 1) bs st := by
  unfold Ctx.Go
  rw [AllocGo]
  exact (run_kept h).monoR fun _ ⟨h1, h2⟩ ↦ h1.imp_right fun h1 ↦ ⟨h2, h1.mono fun _ _ h ↦ ⟨trivial, h⟩⟩

/-- The end of the claim's walk. -/
theorem go_end (h : Eventually (x.w.tr bs) (fun s ↦ x.stp s ∨ End bs s) st) : x.Go End 0 bs st := by
  unfold Ctx.Go
  rw [AllocGo]
  exact (run_kept h).monoR fun _ ⟨h1, h2⟩ ↦ h1.imp_right fun h1 ↦ ⟨h2, h1⟩

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFolds
