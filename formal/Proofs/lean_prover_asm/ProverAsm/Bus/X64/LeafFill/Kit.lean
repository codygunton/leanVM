module

public import ProverAsm.Bus.X64.LeafFill.Cuts
public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.Runtime.X64.RtFrame
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import ProverX64V3Clmul.Runtime.Ghost.Heap

/-!
# `LeafBlock::fill`: its memory and its runtime

- `Ctx`: a call; `Ok`: what its precondition gives.
- Every region of a cut is of a kind (`Kd`): the frame, bytes that the call only reads (`RdB`), output slots (`OutB`), bytes
  of the coefficients' buffer (`HeapB`). Bytes of two kinds are distinct (`kb_disj`), so a cut whose regions have
  kinds (`kindsOk`) has apart regions (`fresh`).
- `Core bf`: what holds at each cut: the label regions' bases, and the runtime with the buffer `bf` live, if any.
- `RegIn`: every region's bytes are the frame's, bytes that the call only reads (in a read-only region), the output's or the buffer's. So a cut's regions are the run's
  (`At.inRun`), for any run `ρ` that has the call's bytes (`InRun`).
- `edge`: a walk's leaf at a cut, from one check (`eOk`), the new regions' kinds, the aliases and the cut's own facts.
- `rd_kept`: a byte that the call only reads is as at the entry.
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (LeafBlock Term Source)
open ProverAsm.Bus.X64.LayoutTables (NewBlk)
open ProverX64V3Clmul.Runtime (LiveApart.of_kept)

set_option Elab.async false

@[expose] public section

/-- **A call of `fill`**: the runtime, the stack's bytes and its state at the entry; the block, its terms' buffer, the first row, the
output's slots, the columns and their words' addresses; the bytes that hold them; the entry. -/
structure Ctx where
  rt : Runtime
  S : Nat
  σ0 : RtState
  lb : LeafBlock
  tp : BitVec 64
  z0 : Nat
  out : Array (Option E)
  cols : List (List K)
  cs : List (BitVec 64)
  inputs : BitVec 64 → Prop
  m0 : MachineData

namespace Ctx

variable (x : Ctx)

/-- The output, its slots' number, the terms' number, the buffer's size. -/
abbrev op : BitVec 64 := reg x.m0 .rdx
abbrev N : Nat := x.out.size
abbrev T : Nat := x.lb.terms.size
abbrev H : Nat := 96 * x.T

/-- **The rows that `fill` computes**: those of the slots that the block has. -/
abbrev n : Nat := min (x.lb.rows - x.z0) x.N

/-- The frame's base. -/
abbrev fb : BitVec 64 := rspOf x.m0 - BitVec.ofNat 64 320

section
variable [Kraken.Labels]

/-- The label region `j`'s base (ghosts 18 to 23). -/
def lab (j : Nat) : BitVec 64 :=
  match j with
  | 18 => addrOf ".LCPI382_0" | 19 => addrOf ".LCPI382_1" | 20 => addrOf ".LCPI382_2" | 21 => addrOf oneL
  | 22 => gotAddr "posix_memalign" | _ => gotAddr "free"

/-- A byte that the call only reads: an input, or one of the two GOT slots. -/
def RdB (a : BitVec 64) : Prop :=
  x.inputs a ∨ ∃ l ∈ ["posix_memalign", "free"], ∃ i < 8, a = gotAddr l + BitVec.ofNat 64 i

end

/-- An output byte. -/
def OutB (a : BitVec 64) : Prop := InRange x.op (24 * x.N) a

/-- A byte that may be the buffer's: the runtime's at the entry, or not data memory then. -/
def HeapB (a : BitVec 64) : Prop := x.σ0.own a ∨ Unm x.m0 a

end Ctx

/-- **What the precondition gives.** -/
structure Ok [Kraken.Labels] (x : Ctx) : Prop where
  pre : RtPre x.rt x.S x.σ0 x.m0
  df : x.m0.df = false
  rsp16 : (rspOf x.m0).toNat % 16 = 8
  frame : 320 ≤ x.S
  /-- The inputs are data memory, off the stack, the runtime and the output. -/
  inp : ∀ a, x.inputs a → (x.m0.dmem.get? a).isSome ∧ ¬ x.σ0.own a ∧ ¬ scratchRet x.m0 x.S a ∧ ¬ x.OutB a
  /-- The output. -/
  slots : SlotsAt x.m0.dmem x.op x.out
  outOff : ∀ i < 24 * x.N, ¬ x.σ0.own (off x.op i) ∧ ¬ scratchRet x.m0 x.S (off x.op i)
  outGot : GotApart x.op (24 * x.N)
  /-- The block, the terms, the columns. -/
  blk : LeafBlockAt x.m0.dmem (reg x.m0 .rdi) x.tp x.lb
  blkNw : NoWrap (reg x.m0 .rdi) 88
  blkIn : ∀ i < 88, x.inputs (off (reg x.m0 .rdi) i)
  tmNw : NoWrap x.tp (48 * x.T)
  tmIn : ∀ i < 48 * x.T, x.inputs (off x.tp i)
  cols : ColsAt x.m0.dmem (reg x.m0 .r8) x.cs x.cols
  colIn : ∀ i < 16 * x.cols.length, x.inputs (off (reg x.m0 .r8) i)
  wordIn : ∀ i (h : i < x.cols.length), ∀ t < 8 * x.cols[i].length, x.inputs (off (x.cs.getD i 0) t)
  /-- The counts. -/
  z0 : (reg x.m0 .rsi).toNat = x.z0
  len : (reg x.m0 .rcx).toNat = x.N
  ncols : (reg x.m0 .r9).toNat = x.cols.length
  z0lt : x.z0 + 3 < 2 ^ 64
  few : x.T < 96076792050570582
  /-- The lanes' rows are `n &&& 4092`. -/
  small : x.N < 4096
  /-- Every row that `fill` reads is in the columns. -/
  cover : ∀ t ∈ x.lb.terms, ∀ i ∈ srcCols t.1, ∀ z < x.n, x.z0 + z < (x.cols.getD i []).length
  /-- The constants. -/
  ro : ∀ t ∈ leafFillRodata, BytesAt x.m0.dmem (addrOf t.1) t.2 ∧ NoWrap (addrOf t.1) t.2.length ∧
    (addrOf t.1).toNat % Statement.tableAlign t.1 = 0 ∧ ∀ i < t.2.length, x.inputs (addrOf t.1 + BitVec.ofNat 64 i)

/-- A region's kind. -/
inductive Kd | frm | rd | out | heap
  deriving DecidableEq

section
variable [Kraken.Labels] (x : Ctx)

/-- A byte of a region of kind `k`. -/
def KB : Kd → BitVec 64 → Prop
  | .frm, a => x.fb.toNat ≤ a.toNat ∧ a.toNat < x.fb.toNat + (328)
  | .rd, a => x.RdB a
  | .out, a => x.OutB a
  | .heap, a => x.HeapB a

/-- The kinds of a cut's regions, `ks` those after the common ones. -/
def kindOf (ks : List Kd) (r : Nat) : Kd := if r = 0 then .frm else if r < 8 then .rd else ks.getD (r - 8) .frm

/-- **A cut's shape**, its kinds `ks`, its regions from `p` on new: the common regions first; two regions not both read-only of two
kinds; a region born exactly when it is the heap's; no old region the heap's; the regions of bytes that the call only reads read-only. -/
def kindsOk (B : Cut2) (ks : List Kd) (p : Nat) (bd : List (Sym × Nat)) : Bool :=
  B.rs.take 8 == rs0 && B.rs.length == 8 + ks.length && B.dirty == [(0, 0, 320)] && B.labels == labsAt &&
    B.bounds == labB ++ bd && decide (8 ≤ p) && B.rs.all (fun q ↦ decide (0 < q.2)) &&
    ((List.range B.rs.length).all fun r ↦ decide (r < p) ||
      (List.range B.rs.length).all (fun r2 ↦ r2 == r || (B.ro.contains r && B.ro.contains r2) || kindOf ks r != kindOf ks r2) &&
        (B.born.contains r == (kindOf ks r == .heap))) &&
    (List.range B.rs.length).all fun r ↦ (kindOf ks r != .heap || decide (p ≤ r)) && (kindOf ks r != .rd || B.ro.contains r)

/-- **The runtime at a later state.** -/
structure Now (σ : RtState) (d : MachineData) : Prop where
  df : d.df = false
  inv : x.rt.Inv σ d.dmem
  live : LiveApart σ d.dmem
  tail : RtTail x.σ0 σ x.m0.dmem d.dmem
  own : ∀ q, σ.own q → x.σ0.own q ∨ Unm x.m0 q
  hole : HoleKept x.m0 d

/-- **The coefficients' buffer** `bf`, if there is one: the only new live block, aligned. -/
def BfAt (bf : Option (BitVec 64)) (σ : RtState) (d : MachineData) : Prop :=
  match bf with
  | none => σ.live = x.σ0.live
  | some p => σ.live = (p, x.H) :: x.σ0.live ∧ NewBlk x.σ0 x.m0 σ d p x.H ∧ p.toNat % 32 = 0

/-- **What holds at each cut.** -/
def Core (bf : Option (BitVec 64)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∀ j, 18 ≤ j → j < 24 → g j = Ctx.lab j) ∧ ∃ σ, Now x σ d ∧ BfAt x bf σ d

/-- A byte that a step writes besides the frame: of the output, or of the buffer. -/
def WB (bf : Option (BitVec 64)) (a : BitVec 64) : Prop := x.OutB a ∨ ∃ p, bf = some p ∧ InRange p x.H a

/-- A byte of the buffer. -/
def InBuf (bf : Option (BitVec 64)) (a : BitVec 64) : Prop := ∃ p, bf = some p ∧ InRange p x.H a

/-- A range of data memory in the buffer. -/
def HeapIn (bf : Option (BitVec 64)) (d : DataMem) (b : BitVec 64) (len : Nat) : Prop :=
  Mapped d b len ∧ ∀ i < len, InBuf x bf (b + BitVec.ofNat 64 i)

/-- **Every region's bytes** are the frame's, bytes that the call only reads (the region read-only), the output's or the buffer's. -/
def RegIn (bf : Option (BitVec 64)) (A : Cut2) (g : Nat → BitVec 64) : Prop :=
  ∀ r b n, (A.regions g)[r]? = some (b, n) → ∀ i < n,
    KB x .frm (b + BitVec.ofNat 64 i) ∨ (r ∈ A.ro ∧ x.RdB (b + BitVec.ofNat 64 i)) ∨ x.OutB (b + BitVec.ofNat 64 i) ∨ InBuf x bf (b + BitVec.ofNat 64 i)

/-- The outer memory and the heap part, the same at each cut. -/
abbrev Oo : BitVec 64 → Prop := RtOut x.σ0 x.S 320 x.m0
abbrev Hh : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ a ↦ x.OutB a ∨ x.HeapB a

end

/-- **At the cut `A`** with the facts `Q`. -/
structure At [Host] (k : Nat) (x : Ctx) (bf : Option (BitVec 64)) (A : Cut2) (Q : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (st : MachineState) : Prop extends
    At2 k x.m0 320 (Oo x) (Hh x) A (fun g d ↦ Core x bf g d ∧ Q g d) g st (rtRel x.σ0.own) where
  inReg : RegIn x bf A g

/-- **The run `ρ` has the call's bytes**: its stack, its inputs and its output, and the runtime's functions with `Sr` bytes of stack. -/
structure InRun [Host] (ρ : RunCfg) (x : Ctx) (Sr : Nat) : Prop where
  heap : ρ.Heap x.rt Sr
  stk : ρ.OnStk x.S x.m0
  inp : ∀ d a, x.inputs a → ρ.Rd d a
  out : ∀ d a, x.OutB a → ρ.Rd d a ∧ ρ.Wr d a

/-- **An edge's check.** -/
def eOk (σ : List (Nat × Sym)) (A B : Cut2) (ks : List Kd) (p : Nat) (bd : List (Sym × Nat)) (S : SState)
    (lim : List (Nat × Nat × Nat)) : Bool :=
  edgeOk2 σ A B p S ((0, 0, 320) :: lim) && σ.all (fun q ↦ decide (24 ≤ q.1)) && kindsOk B ks p bd &&
    A.rs.take 8 == rs0 && A.dirty.all (· == (0, 0, 320))

end

public section

section
variable [Kraken.Labels] {x : Ctx}

/-! ## The kinds -/

theorem Ok.fb_nat (hx : Ok x) : x.fb.toNat = (rspOf x.m0).toNat - 320 ∧ 320 ≤ (rspOf x.m0).toNat ∧
    (rspOf x.m0).toNat + 8 ≤ 2 ^ 64 := by
  have h := hx.pre.1
  have h1 := h.1
  have h2 := h.2.1
  have := hx.frame
  exact ⟨frame_nat h hx.frame, by omega, h2⟩

/-- A frame byte is on the stack. -/
theorem Ok.frm_stack (hx : Ok x) {a : BitVec 64} (h : KB x .frm a) : scratchRet x.m0 x.S a := by
  obtain ⟨h1, h2, h3⟩ := hx.fb_nat
  have := hx.frame
  simp only [KB, h1] at h
  exact (scratchRet_nat hx.pre.1).mpr (by omega)

theorem Ok.got (hx : Ok x) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    (x.m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i)).isSome ∧ ¬ x.σ0.own (gotAddr l + BitVec.ofNat 64 i) ∧
      ¬ scratchRet x.m0 x.S (gotAddr l + BitVec.ofNat 64 i) ∧ ¬ x.OutB (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, h5, h6⟩ := hx.pre
  obtain ⟨h1, -, h3⟩ := h5.1 l hl
  exact ⟨h1.1 i hi, h3 i hi, h6 l hl i hi, hx.outGot l hl i hi⟩

/-- **A byte that the call only reads**: data memory, off the runtime, the stack and the output. -/
theorem Ok.rd (hx : Ok x) {a : BitVec 64} (h : x.RdB a) :
    (x.m0.dmem.get? a).isSome ∧ ¬ x.σ0.own a ∧ ¬ scratchRet x.m0 x.S a ∧ ¬ x.OutB a := by
  rcases h with h | ⟨l, hl, i, hi, rfl⟩
  · exact hx.inp a h
  · refine hx.got ?_ hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp [runtimeSyms]

/-- **An output byte**: data memory, off the runtime and the stack. -/
theorem Ok.out (hx : Ok x) {a : BitVec 64} (h : x.OutB a) :
    (x.m0.dmem.get? a).isSome ∧ ¬ x.σ0.own a ∧ ¬ scratchRet x.m0 x.S a := by
  have hnw : NoWrap x.op (24 * x.N) := hx.slots.1
  have hm : Mapped x.m0.dmem x.op (24 * x.N) := hx.slots.2.1
  have := (Sym.inRange_iff hnw).mp h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := x.op) (a := a) (n := 24 * x.N) (by omega) (by omega)
  exact ⟨hm i hi, hx.outOff i hi⟩

omit [Kraken.Labels] in
theorem not_heap {a : BitVec 64} (h1 : (x.m0.dmem.get? a).isSome) (h2 : ¬ x.σ0.own a) : ¬ x.HeapB a := fun h ↦ by
  rcases h with h | h
  · exact h2 h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at h1; cases h1

/-- **Bytes of two kinds are distinct.** -/
theorem kb_disj (hx : Ok x) {k1 k2 : Kd} (hk : k1 ≠ k2) {a : BitVec 64} (h1 : KB x k1 a) (h2 : KB x k2 a) : False := by
  have hst : ∀ {a}, KB x .frm a → (x.m0.dmem.get? a).isSome ∧ ¬ x.σ0.own a := fun h ↦
    ⟨stack_mapped hx.pre.1 (hx.frm_stack h), hx.pre.2.2.2.1 _ (hx.frm_stack h)⟩
  cases k1 <;> cases k2 <;> first
    | exact hk rfl
    | exact (hx.rd h2).2.2.1 (hx.frm_stack h1)
    | exact (hx.rd h1).2.2.1 (hx.frm_stack h2)
    | exact (hx.out h2).2.2 (hx.frm_stack h1)
    | exact (hx.out h1).2.2 (hx.frm_stack h2)
    | exact not_heap (hst h1).1 (hst h1).2 h2
    | exact not_heap (hst h2).1 (hst h2).2 h1
    | exact (hx.rd h1).2.2.2 h2
    | exact (hx.rd h2).2.2.2 h1
    | exact not_heap (hx.rd h1).1 (hx.rd h1).2.1 h2
    | exact not_heap (hx.rd h2).1 (hx.rd h2).2.1 h1
    | exact not_heap (hx.out h1).1 (hx.out h1).2.1 h2
    | exact not_heap (hx.out h2).1 (hx.out h2).2.1 h1

/-- **A range of a kind**: not wrapping, each byte of the kind. -/
@[expose] def InK (x : Ctx) (k : Kd) (b : BitVec 64) (len : Nat) : Prop := NoWrap b len ∧ ∀ i < len, KB x k (b + BitVec.ofNat 64 i)

theorem inK_apart (hx : Ok x) {k1 k2 : Kd} (hk : k1 ≠ k2) {b1 b2 : BitVec 64} {n1 n2 : Nat} (hn1 : 0 < n1) (hn2 : 0 < n2)
    (h1 : InK x k1 b1 n1) (h2 : InK x k2 b2 n2) : Apart b1 n1 b2 n2 := by
  by_contra hc
  obtain ⟨a, ⟨ha1, ha2⟩, ha3, ha4⟩ := common_of_not_apart hn1 hn2 hc
  obtain ⟨i, hi, rfl⟩ := addr_of_range ha1 ha2
  obtain ⟨j, hj, e⟩ := addr_of_range ha3 ha4
  exact kb_disj hx hk (h1.2 i hi) (e ▸ h2.2 j hj)

/-- The common regions' kinds. -/
theorem base_inK (hx : Ok x) {g : Nat → BitVec 64} (hg : ∀ j, 18 ≤ j → j < 24 → g j = Ctx.lab j)
    (h17 : g 17 = x.fb) (h5 : g 5 = reg x.m0 .rdi) {r : Nat} (hr : r < 8) {b : BitVec 64} {len : Nat}
    (h : (rs0.map fun p ↦ (g p.1, p.2))[r]? = some (b, len)) : InK x (kindOf [] r) b len ∧ 0 < len := by
  obtain ⟨h1, h2, h3⟩ := hx.fb_nat
  have got : ∀ l ∈ ["posix_memalign", "free"], InK x .rd (gotAddr l) 8 := fun l hl ↦
    ⟨(hx.pre.2.2.2.2.1.1 l (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> simp [runtimeSyms])).2.1, fun i hi ↦ .inr ⟨l, hl, i, hi, rfl⟩⟩
  have ro : ∀ t ∈ leafFillRodata, InK x .rd (addrOf t.1) t.2.length := fun t ht ↦ by
    obtain ⟨-, h2, -, h4⟩ := hx.ro t ht
    exact ⟨h2, fun i hi ↦ .inl (h4 i hi)⟩
  match r, hr with
  | 0, _ =>
    cases h
    rw [h17]
    refine ⟨⟨by unfold NoWrap; rw [h1]; omega, fun i hi ↦ ?_⟩, by decide⟩
    show x.fb.toNat ≤ _ ∧ _
    rw [toNat_add_ofNat _ _ (by rw [h1]; omega)]
    omega
  | 1, _ => cases h; rw [h5]; exact ⟨⟨hx.blkNw, fun i hi ↦ .inl (hx.blkIn i hi)⟩, by decide⟩
  | 2, _ => cases h; rw [hg 18 (by decide) (by decide)]; exact ⟨ro _ (List.mem_cons_self ..), by decide⟩
  | 3, _ =>
    cases h; rw [hg 19 (by decide) (by decide)]
    exact ⟨ro _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by decide⟩
  | 4, _ =>
    cases h; rw [hg 20 (by decide) (by decide)]
    exact ⟨ro _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), by decide⟩
  | 5, _ =>
    cases h; rw [hg 21 (by decide) (by decide)]
    exact ⟨ro _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), by decide⟩
  | 6, _ => cases h; rw [hg 22 (by decide) (by decide)]; exact ⟨got _ (by simp), by decide⟩
  | 7, _ => cases h; rw [hg 23 (by decide) (by decide)]; exact ⟨got _ (by simp), by decide⟩

omit [Kraken.Labels] in
theorem kindOf_base {ks : List Kd} {r : Nat} (hr : r < 8) : kindOf ks r = kindOf [] r := by
  unfold kindOf; split <;> simp

/-! ## The runtime -/

/-- **A write** to bytes that are neither the runtime's now nor its GOT slots' keeps the runtime. -/
theorem Now.write {σ : RtState} {d1 d2 : MachineData} (h : Now x σ d1) {W : BitVec 64 → Prop}
    (hs : SameOutside d1.dmem d2.dmem W) (hk : Kept d1.dmem d2.dmem) (hdf : d2.df = d1.df) (hW : ∀ q, W q → ¬ σ.own q)
    (hn : ∀ q, W q → (d1.dmem.get? q).isSome)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) : Now x σ d2 :=
  ⟨hdf.trans h.df, x.rt.inv_frame σ _ _ h.inv fun q hq ↦ hs q fun hw ↦ hW q hw hq, LiveApart.of_kept h.live hk,
    h.tail.frame hs hg, h.own, fun q hq h0 ↦ by
      have h1 := h.hole q hq h0
      rw [hs q fun hw ↦ ?_]
      · exact h1
      · have := hn q hw; rw [Option.isNone_iff_eq_none.mp h1] at this; cases this⟩

omit [Kraken.Labels] in
theorem BfAt.write {bf : Option (BitVec 64)} {σ : RtState} {d1 d2 : MachineData} (h : BfAt x bf σ d1)
    (hk : Kept d1.dmem d2.dmem) : BfAt x bf σ d2 := by
  cases bf with
  | none => exact h
  | some p => exact ⟨h.1, h.2.1.kept hk, h.2.2⟩

omit [Kraken.Labels] in
/-- A byte that a step writes besides the frame is the output's, or the heap's. -/
theorem WB.hh {bf : Option (BitVec 64)} {σ : RtState} {d : MachineData} (hb : BfAt x bf σ d) {a : BitVec 64} (h : WB x bf a) :
    x.OutB a ∨ x.HeapB a := by
  rcases h with h | ⟨p, rfl, h⟩
  · exact .inl h
  · obtain ⟨-, ⟨-, hnw, hby⟩, -⟩ := hb
    have := (Sym.inRange_iff hnw).mp h
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := p) (a := a) (n := x.H) (by omega) (by omega)
    exact .inr (hby i hi).1

/-- **A byte that a step writes** is not the runtime's now, nor one of its GOT slots', and is data memory. -/
theorem write_ok (hx : Ok x) {bf : Option (BitVec 64)} {σ : RtState} {d : MachineData} (hn : Now x σ d) (hb : BfAt x bf σ d)
    (hk : KeptRel (rtRel x.σ0.own) x.m0.dmem d.dmem) {a : BitVec 64} (h : KB x .frm a ∨ WB x bf a) :
    ¬ σ.own a ∧ (d.dmem.get? a).isSome ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i := by
  have own : (x.m0.dmem.get? a).isSome → ¬ x.σ0.own a → ¬ σ.own a := fun h1 h2 h3 ↦ not_heap h1 h2 (hn.own a h3)
  rcases h with h | h | ⟨p, rfl, h⟩
  · have hs := hx.frm_stack h
    have h1 := stack_mapped hx.pre.1 hs
    have h2 := hx.pre.2.2.2.1 a hs
    exact ⟨own h1 h2, hk.getRt h2 h1, fun l hl i hi e ↦ (hx.got hl hi).2.2.1 (e ▸ hs)⟩
  · obtain ⟨h1, h2, h3⟩ := hx.out h
    exact ⟨own h1 h2, hk.getRt h2 h1, fun l hl i hi e ↦ (hx.got hl hi).2.2.2 (e ▸ h)⟩
  · obtain ⟨hl, ⟨hm, hnw, hby⟩, -⟩ := hb
    have := (Sym.inRange_iff hnw).mp h
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := p) (a := a) (n := x.H) (by omega) (by omega)
    refine ⟨(hby i hi).2, hm i hi, fun l hl' j hj e ↦ ?_⟩
    have hg := hn.tail.1.2.1 (p, x.H) (by rw [hl]; exact List.mem_cons_self ..) l hl' j hj
    rw [← e] at hg
    exact hg h

end

/-! ## The cuts -/

section
variable [Host] {k : Nat} {x : Ctx} {bf : Option (BitVec 64)} {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A cut's regions are the run's.** -/
theorem At.inRun {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hx : Ok x) (hA : At k x bf A Q g st) : A.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g := by
  intro r b n hb i hi
  rcases hA.inReg r b n hb i hi with h | ⟨h1, h⟩ | h | ⟨p, rfl, h⟩
  · exact (hr.heap.acc.stk _ _ (hr.stk _ (hx.frm_stack h))).imp_right fun h _ ↦ h
  · refine ⟨?_, fun h2 ↦ absurd h1 h2⟩
    rcases h with h | ⟨l, hl, j, hj, e⟩
    · exact hr.inp _ _ h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rw [e]
      rcases hl with rfl | rfl <;> exact hr.heap.got_in (by simp [runtimeSyms]) (by decide) _ hj
  · exact (hr.out _ _ h).imp_right fun h _ ↦ h
  · obtain ⟨⟨-, σ, hn, hl, ⟨-, hnw, -⟩, -⟩, -⟩ := hA.p
    have := (Sym.inRange_iff hnw).mp h
    obtain ⟨j, hj, e⟩ := addr_of_range (b := p) (a := b + BitVec.ofNat 64 i) (n := x.H) (by omega) (by omega)
    rw [e]
    exact (hr.heap.live_in hn.inv hn.live (by rw [hl]; exact List.mem_cons_self ..) hj).imp_right fun h _ ↦ h

/-- The common regions of a cut. -/
theorem base_region {d : MachineData} (h : A.rs.take 8 = rs0) {r : Nat} (hr : r < 8) :
    (A.envAt k g d).regions[r]? = (rs0.map fun p ↦ (g p.1, p.2))[r]? := by
  show (A.regions g)[r]? = _
  rw [Cut.regions_get, List.getElem?_map, ← h, List.getElem?_take, ite_eq_left hr]

theorem At.g17 (hA : At k x bf A Q g st) : g 17 = x.fb := hA.fixed.base_eq
theorem At.g5 (hA : At k x bf A Q g st) : g 5 = reg x.m0 .rdi := hA.fixed.regs .rdi

/-- **A walk from a cut**, in the run `ρ`. -/
theorem At.walk {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : NativeRustcX64.Placed code k) (hx : Ok x)
    (hA : At k x bf A Q g st) {lv : List Leaf} (hw : Sym.run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually ρ.tr R st') lv) : Eventually ρ.tr R st :=
  hA.toAt2.walkA hr.heap.acc hp (hA.inRun hr hx) hw hret cont

/-- A byte in the frame's ranges. -/
theorem lim0 (hA : At k x bf A Q g st) (h : A.rs.take 8 = rs0) {d : MachineData} {a : BitVec 64} {lo hi : Nat} (hh : hi ≤ 320)
    (ha : InLim (A.envAt k g d) [(0, lo, hi)] a) : KB x .frm a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  rw [List.mem_singleton] at hq
  subst hq
  rw [base_region h (r := 0) (by decide)] at hb
  cases hb
  rw [hA.g17] at h1 h2
  simp only [KB]
  simp only at h1 h2
  omega

/-- **What the function has changed** at a cut: the frame, the output, the heap. -/
theorem At.changed (hA : At k x bf A Q g st) (h : A.rs.take 8 = rs0) (hd : ∀ q ∈ A.dirty, q = (0, 0, 320)) :
    SameOutside x.m0.dmem st.data.dmem fun a ↦ KB x .frm a ∨ x.OutB a ∨ x.HeapB a ∨ LowStack x.S 320 x.m0 a := by
  refine hA.frame.mono fun a ha ↦ ?_
  rcases ha with ha | (ha | ha) | (ha | ha) | ha
  · obtain ⟨q, hq, h'⟩ := ha
    exact .inl (lim0 hA h (le_refl 320) ⟨_, List.mem_singleton_self _, hd q hq ▸ h'⟩)
  · exact .inr (.inl ha)
  · exact .inr (.inr (.inl ha))
  · exact .inr (.inr (.inl (.inl ha)))
  · exact .inr (.inr (.inr ha))
  · exact .inr (.inr (.inl (.inr ha)))

/-- **A byte that the call only reads is as at the entry.** -/
theorem At.rd_kept (hx : Ok x) (hA : At k x bf A Q g st) (h : A.rs.take 8 = rs0) (hd : ∀ q ∈ A.dirty, q = (0, 0, 320)) {a : BitVec 64}
    (ha : x.RdB a) : st.data.dmem.get? a = x.m0.dmem.get? a := by
  obtain ⟨h1, h2, h3, h4⟩ := hx.rd ha
  refine hA.changed h hd a fun hc ↦ ?_
  rcases hc with hc | hc | hc | hc
  · exact h3 (hx.frm_stack hc)
  · exact h4 hc
  · exact not_heap h1 h2 hc
  · exact h3 (lowStack_ret hx.pre.1 hx.frame hc)

/-- What a leaf writes. -/
theorem leaf_same (hA : At k x bf A Q g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S ((0, 0, 320) :: lim) = true) (h : A.rs.take 8 = rs0) :
    SameOutside st.data.dmem st'.data.dmem fun a ↦ KB x .frm a ∨ InLim (A.envAt k g st.data) lim a :=
  (hm.sameOutside_within hA.wf hw).mono fun a ha ↦ by
    rcases inLim_append.mp (show InLim _ ([(0, 0, 320)] ++ lim) a from ha) with h' | h'
    · exact .inl (lim0 hA h (le_refl _) h')
    · exact .inr h'

/-- **The core facts across a leaf** that writes the frame and `WB`. -/
theorem Core.leaf (hx : Ok x) (hA : At k x bf A Q g st) (h : A.rs.take 8 = rs0) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S ((0, 0, 320) :: lim) = true) (hlim : ∀ a, InLim (A.envAt k g st.data) lim a → WB x bf a)
    {g' : Nat → BitVec 64} (hg : ∀ j < 24, g' j = g j) : Core x bf g' st'.data := by
  obtain ⟨⟨hl, σ, hn, hb⟩, -⟩ := hA.p
  have hk := hm.kept_ro hA.wf
  have hs := leaf_same hA hm hw h
  have hq : ∀ a, (KB x .frm a ∨ InLim (A.envAt k g st.data) lim a) → KB x .frm a ∨ WB x bf a := fun a h ↦ h.imp_right (hlim a)
  exact ⟨fun j h1 h2 ↦ (hg j h2).trans (hl j h1 h2), σ,
    hn.write hs hk hm.df (fun q h ↦ (write_ok hx hn hb hA.kept (hq q h)).1) (fun q h ↦ (write_ok hx hn hb hA.kept (hq q h)).2.1)
      fun l hl i hi h ↦ (write_ok hx hn hb hA.kept (hq _ h)).2.2 l hl i hi rfl, hb.write hk⟩

/-- The pools' and the frame's alignments. -/
theorem labB_ok (hx : Ok x) (h : A.rs.take 8 = rs0) {d : MachineData} (hg : ∀ j, 18 ≤ j → j < 24 → g j = Ctx.lab j)
    (h17 : g 17 = x.fb) : ∀ q ∈ labB, (q.1.eval (A.envAt k g d)).toNat < q.2 := by
  have hand : ∀ (v : BitVec 64) (e : Nat), v.toNat % 2 ^ e = 0 → (BinOp.apply .and .W64 v (BitVec.ofNat 64 (2 ^ e - 1))).toNat < 1 ∨
      64 ≤ e := fun v e hv ↦ by
    by_cases he : e < 64
    · left
      have hlt : 2 ^ e - 1 < 2 ^ 64 := by
        have : 2 ^ e ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
        have := Nat.two_pow_pos e
        omega
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.and_two_pow_sub_one_eq_mod, hv]
      decide
    · right; omega
  have hro : ∀ t ∈ leafFillRodata, (addrOf t.1).toNat % Statement.tableAlign t.1 = 0 := fun t ht ↦ (hx.ro t ht).2.2.1
  have hbase : ∀ r < 8, (A.envAt k g d).base r = (((rs0.map fun p ↦ (g p.1, p.2))[r]?).map (·.1)).getD 0 := fun r hr ↦ by
    unfold Env.base; rw [base_region h hr]
  obtain ⟨h1, h2, h3⟩ := hx.fb_nat
  have h16 := hx.rsp16
  intro q hq
  simp only [labB, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · have := hro _ (List.mem_cons_self ..)
    show (BinOp.apply .and .W64 ((A.envAt k g d).base 2 + BitVec.ofInt 64 0) _).toNat < 1
    rw [hbase 2 (by decide), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    show (BinOp.apply .and .W64 (g 18) _).toNat < 1
    rw [hg 18 (by decide) (by decide)]
    exact (hand _ 4 this).resolve_right (by decide)
  · have := hro _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    show (BinOp.apply .and .W64 ((A.envAt k g d).base 3 + BitVec.ofInt 64 0) _).toNat < 1
    rw [hbase 3 (by decide), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    show (BinOp.apply .and .W64 (g 19) _).toNat < 1
    rw [hg 19 (by decide) (by decide)]
    exact (hand _ 5 this).resolve_right (by decide)
  · have := hro _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    show (BinOp.apply .and .W64 ((A.envAt k g d).base 4 + BitVec.ofInt 64 0) _).toNat < 1
    rw [hbase 4 (by decide), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    show (BinOp.apply .and .W64 (g 20) _).toNat < 1
    rw [hg 20 (by decide) (by decide)]
    exact (hand _ 4 this).resolve_right (by decide)
  · show (BinOp.apply .and .W64 ((A.envAt k g d).base 0 + BitVec.ofInt 64 ((120 : Nat) : Int)) _).toNat < 1
    rw [hbase 0 (by decide), BitVec.ofInt_natCast]
    show (BinOp.apply .and .W64 (g 17 + _) _).toNat < 1
    rw [h17]
    refine (hand _ 4 ?_).resolve_right (by decide)
    rw [toNat_add_ofNat _ _ (by rw [h1]; omega), h1]
    omega

/-- **The new regions of a cut**, given the kinds of its regions after the common ones. -/
theorem fresh (hx : Ok x) {ks : List Kd} {p : Nat} {bd : List (Sym × Nat)} (hok : kindsOk B ks p bd = true)
    {g' : Nat → BitVec 64} {d : MachineData} (hc : Core x bf g' d) (h17 : g' 17 = x.fb) (h5 : g' 5 = reg x.m0 .rdi)
    (hk : KeptRel (rtRel x.σ0.own) x.m0.dmem d.dmem)
    (hreg : ∀ r, 8 ≤ r → ∀ b len, (B.regions g')[r]? = some (b, len) → InK x (kindOf ks r) b len)
    (hheap : ∀ r, p ≤ r → kindOf ks r = .heap → ∀ b len, (B.regions g')[r]? = some (b, len) → Mapped d.dmem b len) :
    Fresh2 x.m0 d (Oo x) B g' p := by
  simp only [kindsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    bne_iff_ne] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hrs, hlen⟩, -⟩, -⟩, -⟩, hp8⟩, hpos⟩, hall⟩, -⟩ := hok
  have hlt : ∀ {r b len}, (B.regions g')[r]? = some (b, len) → r < B.rs.length ∧ 0 < len := fun {r b len} hb ↦ by
    rw [Cut.regions_get] at hb
    obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp hb
    cases e
    exact ⟨(List.getElem?_eq_some_iff.mp hq).1, hpos q (List.mem_of_getElem? hq)⟩
  have h8 : ∀ {r}, r < 8 → (B.regions g')[r]? = (rs0.map fun p ↦ (g' p.1, p.2))[r]? := fun {r} hr ↦ by
    rw [Cut.regions_get, List.getElem?_map, ← hrs, List.getElem?_take, ite_eq_left hr]
  have hany : ∀ r b len, (B.regions g')[r]? = some (b, len) → InK x (kindOf ks r) b len := fun r b len hb ↦ by
    rcases Nat.lt_or_ge r 8 with hr | hr
    · rw [kindOf_base hr]
      refine (base_inK hx hc.1 h17 h5 hr ?_).1
      rw [← h8 hr]
      exact hb
    · exact hreg r hr b len hb
  intro r hr b len hb
  obtain ⟨hr', hl0⟩ := hlt hb
  obtain ⟨hpair, hborn⟩ := (hall r hr').resolve_left (by omega)
  have hin := hany r b len hb
  have hkind : ∀ i < len, KB x (kindOf ks r) (b + BitVec.ofNat 64 i) := hin.2
  refine ⟨?_, hin.1, fun r2 b2 n2 hne hb2 hro ↦ ?_, fun hnb i hi ho ↦ ?_, fun hb' i hi ↦ ?_⟩
  · cases hq : kindOf ks r with
    | heap => exact hheap r hr hq b len hb
    | frm =>
      intro i hi
      have h := hkind i hi
      rw [hq] at h
      have hs := hx.frm_stack h
      exact hk.getRt (hx.pre.2.2.2.1 _ hs) (stack_mapped hx.pre.1 hs)
    | rd =>
      intro i hi
      have h := hkind i hi
      rw [hq] at h
      exact hk.getRt (hx.rd h).2.1 (hx.rd h).1
    | out =>
      intro i hi
      have h := hkind i hi
      rw [hq] at h
      exact hk.getRt (hx.out h).2.1 (hx.out h).1
  · obtain ⟨hr2, hl2⟩ := hlt hb2
    rcases hpair r2 hr2 with (h | ⟨h1, h2⟩) | h
    · exact absurd h hne
    · rw [List.contains_eq_mem, decide_eq_true_eq] at h1 h2
      rcases hro with h | h
      · exact absurd h1 h
      · exact absurd h2 h
    · exact inK_apart hx h hl0 hl2 hin (hany r2 b2 n2 hb2)
  · have hnh : kindOf ks r ≠ .heap := fun e ↦ by
      rw [e, List.contains_eq_mem] at hborn
      exact hnb (by simpa using hborn)
    have h := hkind i hi
    refine hnh ?_
    by_contra hne
    rcases ho with ho | ho
    · exact kb_disj hx hne h (.inl ho : KB x .heap _)
    · have hs := lowStack_ret hx.pre.1 hx.frame ho
      cases hq : kindOf ks r with
      | heap => exact hne hq
      | rd => rw [hq] at h; exact (hx.rd h).2.2.1 hs
      | out => rw [hq] at h; exact (hx.out h).2.2 hs
      | frm =>
        rw [hq] at h
        have := (lowStack_nat hx.pre.1 hx.frame).mp ho
        have hfb := hx.fb_nat.1
        simp only [KB] at h
        omega
  · have hh : kindOf ks r = .heap := by
      rw [List.contains_eq_mem, decide_eq_true hb'] at hborn
      simpa using hborn.symm
    have h := hkind i hi
    rw [hh] at h
    rcases h with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

/-- **A cut's regions, from their kinds.** -/
theorem regIn_of (hx : Ok x) {ks : List Kd} {p : Nat} {bd : List (Sym × Nat)} (hok : kindsOk B ks p bd = true) {g' : Nat → BitVec 64}
    (hg : ∀ j, 18 ≤ j → j < 24 → g' j = Ctx.lab j) (h17 : g' 17 = x.fb) (h5 : g' 5 = reg x.m0 .rdi)
    (hreg : ∀ r, 8 ≤ r → ∀ b len, (B.regions g')[r]? = some (b, len) → InK x (kindOf ks r) b len)
    (hheap : ∀ r, p ≤ r → kindOf ks r = .heap → ∀ b len, (B.regions g')[r]? = some (b, len) → ∀ i < len, InBuf x bf (b + BitVec.ofNat 64 i)) :
    RegIn x bf B g' := by
  simp only [kindsOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hrs, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hk⟩ := hok
  intro r b n hb i hi
  have hr : r < B.rs.length := by
    have h := hb
    rw [Cut.regions_get] at h
    obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.mp h
    exact (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨k1, k2⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hk r (List.mem_range.mpr hr))
  have hin : InK x (kindOf ks r) b n := by
    rcases Nat.lt_or_ge r 8 with h8 | h8
    · rw [kindOf_base h8]
      refine (base_inK hx hg h17 h5 h8 ?_).1
      rw [List.getElem?_map, ← hrs, List.getElem?_take, ite_eq_left h8, ← Cut.regions_get]
      exact hb
    · exact hreg r h8 b n hb
  have h := hin.2 i hi
  cases hq : kindOf ks r with
  | frm => rw [hq] at h; exact .inl h
  | rd =>
    rw [hq] at h k2
    exact .inr (.inl ⟨by simpa using k2, h⟩)
  | out => rw [hq] at h; exact .inr (.inr (.inl h))
  | heap =>
    rw [hq] at k1
    exact .inr (.inr (.inr (hheap r (by simpa using k1) hq b n hb i hi)))

/-- **A cut that does not mention ghost `j` holds with it set to any value.** -/
theorem At.update (hA : At k x bf A Q g st) {j : Nat} {w : BitVec 64} (hj : 24 ≤ j) (hrs : ∀ p ∈ A.rs, p.1 ≠ j)
    (hS : stFree (some j) A.S = true) (hQ : Q (setG g j w) st.data) : At k x bf A Q (setG g j w) st := by
  obtain ⟨⟨hl, hc⟩, -⟩ := hA.p
  refine ⟨hA.toAt2.update (by omega) hrs hS (fun _ ↦ Iff.rfl) ⟨⟨fun i h1 h2 ↦ (setG_ne (by omega)).trans (hl i h1 h2), hc⟩, hQ⟩, ?_⟩
  unfold RegIn
  rw [regions_setG hrs]
  exact hA.inReg

omit [Host] in
theorem gOf_none [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) : gOf σ env j = env.vars j := by
  have : σ.lookup j = none := List.lookup_eq_none_iff.mpr fun q hq ↦ by simpa using (h q hq).symm
  unfold gOf sv
  rw [this]
  rfl

omit [Host] in
theorem gOf_low [Kraken.Labels] {σ : List (Nat × Sym)} (h : σ.all (fun q ↦ decide (24 ≤ q.1)) = true) {env : Env} :
    ∀ j < 24, gOf σ env j = env.vars j := fun j hj ↦ by
  refine gOf_none fun q hq ↦ ?_
  have := List.all_eq_true.mp h q hq
  simp only [decide_eq_true_eq] at this
  omega

/-- **An edge.** A walk's leaf `S` at `B` under `σ`, its check `eOk`: the writes in `lim` are the output's or the buffer's;
the regions of `B` after the common ones have their kinds; the aliases, the further bounds and the facts `Q'` hold. -/
theorem edge (hx : Ok x) (hA : At k x bf A Q g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {ks : List Kd} {p : Nat} {bd : List (Sym × Nat)}
    {lim : List (Nat × Nat × Nat)} (hok : eOk σ A B ks p bd S lim = true)
    (hlim : ∀ a, InLim (A.envAt k g st.data) lim a → WB x bf a)
    (hreg : ∀ r, 8 ≤ r → ∀ b len, (B.regions (gOf σ (A.envAt k g st.data)))[r]? = some (b, len) → InK x (kindOf ks r) b len)
    (hheap : ∀ r, p ≤ r → kindOf ks r = .heap → ∀ b len, (B.regions (gOf σ (A.envAt k g st.data)))[r]? = some (b, len) →
      HeapIn x bf st.data.dmem b len)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ bd, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) : At k x bf B Q' (gOf σ (A.envAt k g st.data)) st' := by
  simp only [eOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true (l := A.dirty)] at hok
  obtain ⟨⟨⟨⟨hE, hσ⟩, hB⟩, hArs⟩, hAd⟩ := hok
  have hB' := hB
  simp only [kindsOk, Bool.and_eq_true, beq_iff_eq] at hB'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hBrs, -⟩, hBd⟩, -⟩, hBb⟩, -⟩, -⟩, -⟩, -⟩ := hB'
  have hw : writesWithin S ((0, 0, 320) :: lim) = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hE; exact hE.1.1.2
  have hlow := gOf_low (env := A.envAt k g st.data) hσ
  have hk := hm.kept_ro hA.wf
  have hC : Core x bf (gOf σ (A.envAt k g st.data)) st'.data := Core.leaf hx hA hArs hm hw hlim hlow
  have h17 : gOf σ (A.envAt k g st.data) 17 = x.fb := (hlow 17 (by decide)).trans hA.g17
  have h5 : gOf σ (A.envAt k g st.data) 5 = reg x.m0 .rdi := (hlow 5 (by decide)).trans hA.g5
  obtain ⟨⟨-, σ1, hn, hb⟩, -⟩ := hA.p
  refine ⟨hA.toAt2.next hm hpc hE (fresh (bf := bf) hx hB hC h17 h5 (hA.kept.trans hk) hreg
    fun r h1 h2 b len h3 i hi ↦ hk _ ((hheap r h1 h2 b len h3).1 i hi)) hal (fun q hq ↦ ?_) (fun a ha ↦ ?_) ⟨hC, hQ⟩, regIn_of hx hB hC.1 h17 h5 hreg fun r h1 h2 b len h3 ↦ (hheap r h1 h2 b len h3).2⟩
  · rw [hBb] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact labB_ok hx hBrs hC.1 h17 q hq
    · exact hbd q hq
  · have h0 : InLim (A.envAt k g st.data) [(0, 0, 320)] a →
        InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty a := fun h ↦ by
      rw [hBd]
      obtain ⟨q, hq, b, sz, hr, h1, h2⟩ := h
      have hq' := List.mem_singleton.mp hq
      subst hq'
      refine ⟨_, hq, b, sz, ?_, h1, h2⟩
      rw [base_region hArs (r := 0) (by decide)] at hr
      rw [base_region hBrs (r := 0) (by decide), ← hr]
      show some (gOf σ (A.envAt k g st.data) 17, 328) = some (g 17, 328)
      rw [hlow 17 (by decide)]
      rfl
    rcases ha with ha | ha
    · rcases inLim_append.mp ha with ⟨q, hq, h⟩ | h
      · exact .inl (h0 ⟨_, List.mem_singleton_self _, hAd q hq ▸ h⟩)
      · rcases inLim_append.mp (show InLim _ ([(0, 0, 320)] ++ lim) a from h) with h | h
        · exact .inl (h0 h)
        · exact .inr (WB.hh hb (hlim a h))
    · exact .inr ha

/-- **A step that writes the frame only.** -/
@[expose] def Same (x : Ctx) (d d' : MachineData) : Prop := SameOutside d.dmem d'.dmem (KB x .frm) ∧ Kept d.dmem d'.dmem

omit [Host] in
theorem not_inLim_nil {env : Env} {a : BitVec 64} : ¬ InLim env [] a := fun ⟨_, h, _⟩ ↦ by cases h

theorem same_of (hA : At k x bf A Q g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hw : writesWithin S [(0, 0, 320)] = true) (h : A.rs.take 8 = rs0) : Same x st.data st'.data :=
  ⟨(leaf_same hA hm hw h).mono fun _ ha ↦ ha.resolve_right not_inLim_nil, hm.kept_ro hA.wf⟩

omit [Host] in
theorem eOk_parts {σ : List (Nat × Sym)} {ks : List Kd} {p : Nat} {bd : List (Sym × Nat)} {S : SState} {lim : List (Nat × Nat × Nat)}
    (h : eOk σ A B ks p bd S lim = true) : writesWithin S ((0, 0, 320) :: lim) = true ∧ A.rs.take 8 = rs0 ∧
      σ.all (fun q ↦ decide (24 ≤ q.1)) = true := by
  simp only [eOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hE, hσ⟩, -⟩, hA⟩, -⟩ := h
  simp only [edgeOk2, Bool.and_eq_true] at hE
  exact ⟨hE.1.1.2, hA, hσ⟩

/-- **An edge that writes the frame only** to a cut without other regions. -/
theorem edge0 (hx : Ok x) (hA : At k x bf A Q g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} (hok : eOk σ A B [] 8 [] S [] = true)
    (hr : B.rs.length = 8 := by rfl) (hal : B.aliases = [] := by rfl)
    (hQ : Same x st.data st'.data → Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    At k x bf B Q' (gOf σ (A.envAt k g st.data)) st' := by
  have no : ∀ {r : Nat} {b : BitVec 64} {len : Nat} {g' : Nat → BitVec 64}, 8 ≤ r → (B.regions g')[r]? = some (b, len) → False :=
    fun h1 h2 ↦ by rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at h2; cases h2
  obtain ⟨h1, h2, -⟩ := eOk_parts hok
  exact edge hx hA hm hpc hok (fun a h ↦ absurd h not_inLim_nil) (fun r h b len hb ↦ (no h hb).elim)
    (fun r h _ b len hb ↦ (no h hb).elim) (fun q hq ↦ by rw [hal] at hq; cases hq) (fun q hq ↦ by cases hq)
    (hQ (same_of hA hm h1 h2))

omit [Host] in
/-- **The output across a change** that misses it. -/
theorem slots_keep {d d' : DataMem} {X : Array (Option E)} {W : BitVec 64 → Prop} (hs : SameOutside d d' W) (hk : Kept d d')
    (hN : X.size = x.N) (hW : ∀ a, W a → ¬ x.OutB a) (h : SlotsAt d x.op X) : SlotsAt d' x.op X := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun i hi ↦ hk _ (h2 i hi), fun i hi v hv j hj ↦ ?_⟩
  have hl : v.toBytes.length = 24 := ProverAsm.Bus.X64.LayoutTables.E_toBytes_length v
  rw [hs _ fun hw ↦ hW _ hw ?_]
  · exact h3 i hi v hv j hj
  · unfold off Ctx.OutB
    rw [Sym.inRange_iff (by rw [← hN]; exact h1)]
    unfold NoWrap at h1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega

theorem Same.slots (hx : Ok x) {d d' : MachineData} (h : Same x d d') {X : Array (Option E)} (hN : X.size = x.N)
    (hX : SlotsAt d.dmem x.op X) : SlotsAt d'.dmem x.op X :=
  slots_keep h.1 h.2 hN (fun _ h1 h2 ↦ kb_disj hx (k1 := .frm) (k2 := .out) (by decide) h1 h2) hX

end

end

end ProverAsm.Bus.X64.LeafFill
