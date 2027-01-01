module

public import ProverX64V3Clmul.KeccakGkr.Value.Walks
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueJob
public import ProverAsm.Runtime.RunKept
public import ProverAsm.Runtime.LibcWitness.Pool
import ProverAsm.Heavy

/-!
# `AtInstance::value`'s claim closure: a claim, its bytes and its frame

- `Win`: the windows of a walk, for any sets of bytes that the code may read and write; `Win.walk`, `Win.byte`: a walk, and what it leaves.
- `Cx`, `Cx.Ok`: one claim, and what its entry gives.
- `Me`: the memory that the body keeps, with the words `l` of the frame; `Me.walk`: after a walk; `Me.win`: the windows of every walk of the body, the
  frame, regions that are only read, and the worker's accumulator.
- `SlotIs`: the accumulator's words.
-/

namespace ProverX64V3Clmul.KeccakGkr.Value

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.Prove
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off apart_of_off lim_at ldW)
open ProverAsm.FieldE (F192 F192Unreduced mulUnreduced)

@[expose] public section

/-! ## Windows -/

/-- **The windows of a walk** whose code reads `Rd` and writes `Wr`: each is only read (`ro`), or written and apart from the others. -/
structure Win (Rd Wr : BitVec 64 → Prop) (d : DataMem) (rs : List (BitVec 64 × Nat)) (ro : List Nat) : Prop where
  each : ∀ r ∈ rs, Mapped d r.1 r.2 ∧ NoWrap r.1 r.2 ∧ ∀ i < r.2, Rd (r.1 + BitVec.ofNat 64 i)
  ro : ∀ i r, rs[i]? = some r → i ∈ ro ∨ ((∀ j < r.2, Wr (r.1 + BitVec.ofNat 64 j)) ∧ ∀ j r', j ≠ i → rs[j]? = some r' → Apart r.1 r.2 r'.1 r'.2)

/-! ## A claim -/

/-- One claim `c` of the job, entered at `m0` with `S` bytes of stack, `S'` of them for `__tls_get_addr`; `tb` is its thread's block. -/
structure Cx where
  E : VEnv
  M : VModel
  rt : Runtime
  S : Nat
  S' : Nat
  m0 : MachineData
  tb : BitVec 64
  c : Claim

namespace Cx
variable (x : Cx)

/-- The worker's accumulator. -/
def sl : BitVec 64 := slotA x.E.slots x.c.worker

/-- The frame's base: where the call puts its return address. -/
def B : BitVec 64 := rspOf x.m0 - BitVec.ofNat 64 80

/-- The frame's words that the whole body keeps: the claim's end, the saved registers. -/
def base : List (Nat × BitVec 64) :=
  [(16, BitVec.ofNat 64 x.c.stop), (32, reg x.m0 .rbx), (40, reg x.m0 .r12), (48, reg x.m0 .r13), (56, reg x.m0 .r14), (64, reg x.m0 .r15),
    (72, reg x.m0 .rbp)]

/-- The accumulator is in use: its tag's low four bytes are `1`. -/
def Full : Prop := wordOf x.m0.dmem x.sl 4 = 1

instance : Decidable x.Full := instDecidableEqNat (wordOf x.m0.dmem x.sl 4) 1

/-- The tag that the claim leaves, and the value from which it starts. -/
def tag : Nat := if x.Full then slotTag x.m0.dmem x.sl else 1
def a0 : F192Unreduced := if x.Full then ofQ (slotQ x.m0.dmem x.sl) else uzero

/-- The value after the claim's tasks below `i`, and then after the steps of task `i` below `t`. -/
def accT (i : Nat) : F192Unreduced := fold uxor x.a0 ((List.range' x.c.start (i - x.c.start)).map x.M.tv)
def accS (i t : Nat) : F192Unreduced :=
  fold uxor (x.accT i) ((List.range' (i * x.M.chunk) (t - i * x.M.chunk)).map fun t ↦ mulUnreduced (x.M.eqv t) (x.M.sumv t))

section
variable [Kraken.Labels]

/-- What the claim only reads: the job's bytes and its thread's number. -/
def Fix (q : BitVec 64) : Prop := VRd x.E x.M q ∨ Num x.tb q

def Rd (q : BitVec 64) : Prop := Mine x.S x.tb (VRd x.E x.M) (vW x.E x.M x.c) x.m0 q

def Wr (q : BitVec 64) : Prop := vW x.E x.M x.c q ∨ scratchRet x.m0 x.S q

end

/-- The claim's own steps. -/
def tr [Host] : MachineState → (MachineState → Prop) → Prop := RunStepIn Host.exe x.rt.loose x.Rd x.Wr

end Cx

/-- **What the claim's entry gives.** -/
structure Cx.Ok [Kraken.Labels] (x : Cx) : Prop where
  lt : x.c.start < x.c.stop
  le : x.c.stop ≤ x.M.tasks
  w : x.c.worker < x.M.T
  rdi : reg x.m0 .rdi = x.E.env
  rsi : (reg x.m0 .rsi).toNat = x.c.start
  rdx : (reg x.m0 .rdx).toNat = x.c.stop
  stack : StackOk x.m0 x.S
  room : x.S' + 80 ≤ x.S
  budget : x.rt.budget ≤ x.S'
  align : (rspOf x.m0).toNat % 16 = 8
  df : x.m0.df = false
  inv : VInv 0 x.E x.M x.m0.dmem
  off : ∀ q, scratchRet x.m0 x.S q → ¬ VJ x.E x.M q
  num : NumSeen x.S (VJ x.E x.M) x.tb x.c.worker x.m0

/-- A region that the claim only reads, data memory at the entry. -/
def Rg [Kraken.Labels] (x : Cx) (r : BitVec 64 × Nat) : Prop :=
  0 < r.2 ∧ NoWrap r.1 r.2 ∧ ∀ i < r.2, x.Fix (r.1 + BitVec.ofNat 64 i) ∧ (x.m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome

/-- **The memory that the body keeps**: the claim's stack and accumulator are data memory, the bytes that the claim only reads and the return address
are as at the entry, and the frame has its words, `l` those that the place in the body adds. -/
structure Me [Kraken.Labels] (x : Cx) (l : List (Nat × BitVec 64)) (d : DataMem) : Prop where
  map : ∀ q, scratchRet x.m0 x.S q ∨ InRange x.sl 56 q → (d.get? q).isSome
  fix : ∀ q, x.Fix q → d.get? q = x.m0.dmem.get? q
  ret : ∀ i < 8, d.get? (x.B + BitVec.ofNat 64 (80 + i)) = x.m0.dmem.get? (x.B + BitVec.ofNat 64 (80 + i))
  words : ∀ p ∈ x.base ++ l, WordAt d (x.B + BitVec.ofNat 64 p.1) 8 p.2.toNat

/-- **The accumulator holds `u`**, its tag the claim's. -/
def SlotIs (x : Cx) (d : DataMem) (u : F192Unreduced) : Prop :=
  WordAt d (x.sl + BitVec.ofNat 64 0) 8 x.tag ∧ ∀ j < 6, WordAt d (x.sl + BitVec.ofNat 64 (8 + 8 * j)) 8 (qOf u j).toNat

/-- The writes `lim` are in the frame below the return address and off the words `l`, or in the accumulator, region `s`. -/
def avoid (s : Nat) (lim : List (Nat × Nat × Nat)) (l : List (Nat × BitVec 64)) : Bool :=
  (l.all fun p ↦ decide (p.1 + 8 ≤ 88)) &&
    lim.all fun q ↦ if q.1 = 0 then decide (q.2.2 ≤ 80) && l.all fun p ↦ decide (q.2.2 ≤ p.1) || decide (p.1 + 8 ≤ q.2.1)
      else q.1 == s && decide (q.2.2 ≤ 56)

end

public section

section
variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

omit [Host] in
theorem Win.wf [Kraken.Labels] {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (h : Win Rd Wr m.dmem rs ro) : (wenv m rs ro ret).WFRo :=
  ⟨fun _ _ _ hb ↦ (h.each _ (List.mem_of_getElem? hb)).2.1, fun _ _ _ hb ↦ (h.each _ (List.mem_of_getElem? hb)).1,
    fun _ _ _ _ _ _ hr hne hb hb' ↦ ((h.ro _ _ hb).resolve_left hr).2 _ _ (Ne.symm hne) hb'⟩

/-- **A walk of the code**, by the steps of any relation `tr` that has the code's own steps within `Rd` and `Wr`. -/
theorem Win.walk {tr : MachineState → (MachineState → Prop) → Prop} (hl : ∀ s P, step1Acc Rd Wr Host.exe s P → Eventually tr P s) {code : List Directive}
    (hp : Placed code k) {cuts : List Nat} {i : Nat} {S : SState} {lv : List Leaf} {jt : List (Nat × Nat)} (hw : run code jt cuts i S = some lv)
    {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {st : MachineState} (h : Win Rd Wr st.data.dmem rs ro)
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match (wenv st.data rs ro ret) S st.data)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (wenv st.data rs ro ret) k) lv) {P : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (wenv st.data rs ro ret) k st' → Eventually tr P st') lv) : Eventually tr P st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  refine eventually_trans _ _ _ _ (Eventually.of_lift (fun s P h ↦ hl s P (step1Acc_iff.mpr h)) (run_reachesIn (Rd := Rd) (Wr := Wr) hp hw h.wf
    (fun _ h ↦ mem_of_allOf hret h) hm (fun r b n hb i hi ↦ (h.each _ (List.mem_of_getElem? hb)).2.2 i hi)
    fun r b n hb hr i hi ↦ ((h.ro r _ hb).resolve_left hr).1 i hi)) fun st ⟨lf, hlf, h⟩ ↦ mem_of_allOf cont hlf st h

omit [Host] in
/-- A walk keeps a byte that is not where it may write. -/
theorem Win.byte [Kraken.Labels] {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (hwf : (wenv m rs ro ret).WFRo)
    {S : SState} (hm : Match (wenv m rs ro ret) S m') {lim : List (Nat × Nat × Nat)} (hl : writesWithin S lim = true) {q : BitVec 64}
    (hq : ∀ p ∈ lim, ∀ b n, rs[p.1]? = some (b, n) → ∀ i, p.2.1 ≤ i → i < p.2.2 → q ≠ b + BitVec.ofNat 64 i) : m'.dmem.get? q = m.dmem.get? q :=
  hm.sameOutside_within hwf hl q fun ha ↦ by
    obtain ⟨p, hp, b, n, hg, i, h1, h2, e⟩ := lim_at ha
    exact hq p hp b n hg i h1 h2 e

end

section
variable [Kraken.Labels] {x : Cx}

namespace Cx.Ok
variable (hx : x.Ok)
include hx

theorem B_toNat : x.B.toNat = (rspOf x.m0).toNat - 80 ∧ x.S ≤ (rspOf x.m0).toNat ∧ (rspOf x.m0).toNat + 8 ≤ 2 ^ 64 ∧ x.S' + 80 ≤ x.S := by
  obtain ⟨h1, h2, -⟩ := hx.stack
  have h3 := hx.room
  have hr := (rspOf x.m0).isLt
  refine ⟨?_, h1, h2, h3⟩
  unfold Cx.B
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem stk_iff {q : BitVec 64} : scratchRet x.m0 x.S q ↔ (rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (rspOf x.m0).toNat + 8 := by
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  have lo : (rspOf x.m0 - BitVec.ofNat 64 x.S).toNat = (rspOf x.m0).toNat - x.S := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold scratchRet
  rw [Sym.inRange_iff (by rw [lo]; omega), lo]
  omega

theorem fr_nw : NoWrap x.B 88 := by
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  unfold NoWrap
  omega

theorem fr_at {i : Nat} (hi : i < 88) : (x.B + BitVec.ofNat 64 i).toNat = x.B.toNat + i := by
  have := hx.fr_nw
  unfold NoWrap at this
  exact Sym.toNat_add_ofNat _ _ (by omega)

theorem fr_stk {i : Nat} (hi : i < 88) : scratchRet x.m0 x.S (x.B + BitVec.ofNat 64 i) := by
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  rw [hx.stk_iff, hx.fr_at hi]
  omega

/-- The stack is data memory at the entry. -/
theorem stk0 {q : BitVec 64} (hq : scratchRet x.m0 x.S q) : (x.m0.dmem.get? q).isSome := by
  have h := hx.stk_iff.1 hq
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  have lo : (rspOf x.m0 - BitVec.ofNat 64 x.S).toNat = (rspOf x.m0).toNat - x.S := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨j, hj, rfl⟩ := addr_of_range (b := rspOf x.m0 - BitVec.ofNat 64 x.S) (a := q) (n := x.S + 8) (by omega) (by omega)
  exact hx.stack.2.2 j hj

/-! ### The accumulator -/

theorem slots_nw : NoWrap x.E.slots (128 * x.M.T) := hx.inv.noWrap.2.2.2.2.2.2.2.2.2.2

theorem sl_toNat : x.sl.toNat = x.E.slots.toNat + 128 * x.c.worker := by
  have h := hx.slots_nw
  have := hx.w
  unfold NoWrap at h
  exact Sym.toNat_add_ofNat _ _ (by omega)

theorem sl_nw : NoWrap x.sl 56 := by
  have h := hx.slots_nw
  have h1 := hx.w
  have h2 := hx.sl_toNat
  unfold NoWrap at h ⊢
  omega

theorem sl_in {q : BitVec 64} (hq : InRange x.sl 56 q) : InRange x.E.slots (128 * x.M.T) q := slotByte_inRange hx.slots_nw hx.w hq

theorem sl_map {q : BitVec 64} (hq : InRange x.sl 56 q) : (x.m0.dmem.get? q).isSome := by
  obtain ⟨h1, h2⟩ := (Sym.inRange_iff hx.slots_nw).1 (hx.sl_in hq)
  obtain ⟨j, hj, rfl⟩ := addr_of_range h1 h2
  exact hx.inv.slotsMapped j hj

theorem sl_stk {q : BitVec 64} (hq : InRange x.sl 56 q) : ¬ scratchRet x.m0 x.S q := fun h ↦ hx.off q h (.inr (hx.sl_in hq))

theorem fix_off {q : BitVec 64} (hq : x.Fix q) : ¬ scratchRet x.m0 x.S q ∧ ¬ InRange x.sl 56 q :=
  hq.elim (fun h ↦ ⟨fun hs ↦ hx.off q hs (.inl h), fun hs ↦ hx.inv.slotsApart q (hx.sl_in hs) h⟩)
    fun h ↦ ⟨hx.num.stack q h, fun hs ↦ hx.num.job q h (.inr (hx.sl_in hs))⟩

/-! ### The callee's stack -/

theorem low {m : MachineData} (h : rspOf m = x.B) {q : BitVec 64} (hq : scratchRet m x.S' q) :
    scratchRet x.m0 x.S q ∧ (scratch m x.S' q → ∀ i < 88, q ≠ x.B + BitVec.ofNat 64 i) := by
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  have lo : (rspOf m - BitVec.ofNat 64 x.S').toNat = x.B.toNat - x.S' := by rw [h, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold scratchRet at hq
  rw [Sym.inRange_iff (by omega), lo] at hq
  refine ⟨by rw [hx.stk_iff]; omega, fun hs i hi e' ↦ ?_⟩
  unfold scratch at hs
  rw [Sym.inRange_iff (by omega), lo, e', hx.fr_at hi] at hs
  omega

theorem stackOk {m : MachineData} (h : rspOf m = x.B) (hm : ∀ q, scratchRet x.m0 x.S q → (m.dmem.get? q).isSome) : StackOk m x.S' := by
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  exact ⟨by rw [h]; omega, by rw [h]; omega, fun i hi ↦ hm _ (hx.low h (inRange_ofNat hi (by omega))).1⟩

/-- The calling rule at the call, from the frame's base. -/
theorem rule {m : MachineData} (h : rspOf m = x.B) (hd : m.df = false) : CallRule m := by
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  have h4 := hx.align
  exact .of (by rw [h]; omega) hd

/-! ### The windows -/

/-- **The windows of every walk of the closure**: the frame, regions that are only read, the accumulator. -/
theorem win {d : DataMem} (hmap : ∀ q, scratchRet x.m0 x.S q ∨ InRange x.sl 56 q → (d.get? q).isSome)
    (hfix : ∀ q, x.Fix q → d.get? q = x.m0.dmem.get? q) {rds : List (BitVec 64 × Nat)} (hr : ∀ r ∈ rds, Rg x r) :
    Win x.Rd x.Wr d ((x.B, 88) :: (rds ++ [(x.sl, 56)])) (List.range' 1 rds.length) := by
  have slb : ∀ i < 56, InRange x.sl 56 (x.sl + BitVec.ofNat 64 i) := fun i hi ↦ inRange_ofNat hi (by decide)
  have a1 : ∀ r ∈ rds, Apart x.B 88 r.1 r.2 := fun r h ↦
    (apart_of_off (hr r h).1 (by decide) (fun i hi hf ↦ (hx.fix_off ((hr r h).2.2 i hi).1).1 (by
      obtain ⟨h1, h2⟩ := (Sym.inRange_iff hx.fr_nw).1 hf
      obtain ⟨j, hj, e⟩ := addr_of_range h1 h2
      exact e ▸ hx.fr_stk hj)) hx.fr_nw).symm
  have a2 : Apart x.B 88 x.sl 56 :=
    apart_of_off (by decide) (by decide) (fun i hi hs ↦ hx.sl_stk hs (hx.fr_stk hi)) hx.sl_nw
  have a3 : ∀ r ∈ rds, Apart x.sl 56 r.1 r.2 := fun r h ↦
    (apart_of_off (hr r h).1 (by decide) (fun i hi hs ↦ (hx.fix_off ((hr r h).2.2 i hi).1).2 hs) hx.sl_nw).symm
  refine ⟨fun r h ↦ ?_, fun i r hi ↦ ?_⟩
  · rcases List.mem_cons.1 h with rfl | h
    · exact ⟨fun i hi ↦ hmap _ (.inl (hx.fr_stk hi)), hx.fr_nw, fun i hi ↦ .inr (.inr (.inl (hx.fr_stk hi)))⟩
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨-, h1, h2⟩ := hr r h
        exact ⟨fun i hi ↦ by rw [hfix _ (h2 i hi).1]; exact (h2 i hi).2, h1, fun i hi ↦ (h2 i hi).1.elim .inl fun h ↦ .inr (.inr (.inr h))⟩
      · cases List.mem_singleton.1 h
        exact ⟨fun i hi ↦ hmap _ (.inr (slb i hi)), hx.sl_nw, fun i hi ↦ .inr (.inl ⟨hx.w, slb i hi⟩)⟩
  · have tail : ∀ {j : Nat} {r' : BitVec 64 × Nat}, (rds ++ [(x.sl, 56)])[j]? = some r' → (j < rds.length ∧ r' ∈ rds) ∨ (j = rds.length ∧ r' = (x.sl, 56)) :=
      fun {j r'} hj ↦ by
        rcases Nat.lt_or_ge j rds.length with h | h
        · rw [List.getElem?_append_left h] at hj
          exact .inl ⟨h, List.mem_of_getElem? hj⟩
        · rw [List.getElem?_append_right h] at hj
          have h0 : j - rds.length = 0 := by
            have := (List.getElem?_eq_some_iff.mp hj).1
            simpa using this
          rw [h0] at hj
          cases hj
          exact .inr ⟨by omega, rfl⟩
    cases i with
    | zero =>
      cases hi
      refine .inr ⟨fun j hj ↦ .inr (hx.fr_stk hj), fun j r' hj hr' ↦ ?_⟩
      cases j with
      | zero => exact absurd rfl hj
      | succ j => exact (tail hr').elim (fun h ↦ a1 _ h.2) fun h ↦ h.2 ▸ a2
    | succ i =>
      rcases tail hi with ⟨h, -⟩ | ⟨rfl, rfl⟩
      · exact .inl (by simp only [List.mem_range'_1]; omega)
      · refine .inr ⟨fun j hj ↦ .inl ⟨hx.w, slb j hj⟩, fun j r' hj hr' ↦ ?_⟩
        cases j with
        | zero => cases hr'; exact a2.symm
        | succ j => exact (tail hr').elim (fun h ↦ a3 _ h.2) fun h ↦ absurd (congrArg (· + 1) h.1) hj

end Cx.Ok

/-! ## The memory that stays -/

/-- **`Me` across a change** that leaves the kept words, the return address and the bytes that the claim only reads. -/
theorem Me.step {l l' : List (Nat × BitVec 64)} {d d' : DataMem} (h : Me x l d)
    (hk : ∀ q, scratchRet x.m0 x.S q ∨ InRange x.sl 56 q → (d.get? q).isSome → (d'.get? q).isSome)
    (hs : ∀ q, x.Fix q → d'.get? q = d.get? q) (hl : ∀ p ∈ l', p ∈ l)
    (hf : ∀ i, (80 ≤ i ∧ i < 88 ∨ ∃ p ∈ x.base ++ l', p.1 ≤ i ∧ i < p.1 + 8) → d'.get? (x.B + BitVec.ofNat 64 i) = d.get? (x.B + BitVec.ofNat 64 i)) :
    Me x l' d' :=
  ⟨fun q hq ↦ hk q hq (h.map q hq), fun q hq ↦ (hs q hq).trans (h.fix q hq), fun i hi ↦ (hf _ (.inl (by omega))).trans (h.ret i hi), fun p hp ↦
    (h.words p (List.mem_append.2 ((List.mem_append.1 hp).imp_right (hl p)))).of_agree fun i hi ↦ by
      rw [add_off]; exact hf _ (.inr ⟨p, hp, by omega, by omega⟩)⟩

/-- One more word of the frame. -/
theorem Me.cons {l : List (Nat × BitVec 64)} {d : DataMem} {o : Nat} {v : BitVec 64} (h : Me x l d) (hw : WordAt d (x.B + BitVec.ofNat 64 o) 8 v.toNat) :
    Me x ((o, v) :: l) d :=
  ⟨h.map, h.fix, h.ret, fun p hp ↦ by
    rcases List.mem_append.1 hp with hp | hp
    · exact h.words p (List.mem_append_left _ hp)
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hw
      · exact h.words p (List.mem_append_right _ hp)⟩

theorem Me.sub {l l' : List (Nat × BitVec 64)} {d : DataMem} (h : Me x l d) (hl : ∀ p ∈ l', p ∈ l) : Me x l' d :=
  h.step (fun _ _ h ↦ h) (fun _ _ ↦ rfl) hl fun _ _ ↦ rfl

theorem Me.win (hx : x.Ok) {l : List (Nat × BitVec 64)} {d : DataMem} (h : Me x l d) {rds : List (BitVec 64 × Nat)} (hr : ∀ r ∈ rds, Rg x r) :
    Win x.Rd x.Wr d ((x.B, 88) :: (rds ++ [(x.sl, 56)])) (List.range' 1 rds.length) := hx.win h.map h.fix hr

/-- A word of a region that the claim only reads. -/
theorem Me.rd {l : List (Nat × BitVec 64)} {d : DataMem} (h : Me x l d) {a : BitVec 64} {n o v : Nat} (hr : Rg x (a, n)) (ho : o + 8 ≤ n)
    (hw : WordAt x.m0.dmem (a + BitVec.ofNat 64 o) 8 v) : WordAt d (a + BitVec.ofNat 64 o) 8 v :=
  hw.of_agree fun i hi ↦ h.fix _ (by rw [add_off]; exact (hr.2.2 _ (by show o + i < n; omega)).1)

/-- **`Me` after a walk** that writes the frame off the words `l'`, and the accumulator. -/
theorem Me.walk (hx : x.Ok) {l l' : List (Nat × BitVec 64)} {m m' : MachineData} (h : Me x l m.dmem) {rds : List (BitVec 64 × Nat)} {ro : List Nat}
    {ret : BitVec 64} (hwf : (wenv m ((x.B, 88) :: (rds ++ [(x.sl, 56)])) ro ret).WFRo) {S : SState}
    (hm : Match (wenv m ((x.B, 88) :: (rds ++ [(x.sl, 56)])) ro ret) S m') {lim : List (Nat × Nat × Nat)} (hl : writesWithin S lim = true)
    (hsub : ∀ p ∈ l', p ∈ l) (hav : avoid (rds.length + 1) lim (x.base ++ l') = true) : Me x l' m'.dmem := by
  obtain ⟨h88, hav⟩ := Bool.and_eq_true_iff.1 hav
  have h88 : ∀ q ∈ x.base ++ l', q.1 + 8 ≤ 88 := fun q hq ↦ of_decide_eq_true (List.all_eq_true.1 h88 q hq)
  have hav : ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 ≤ 80 ∧ ∀ q ∈ x.base ++ l', p.2.2 ≤ q.1 ∨ q.1 + 8 ≤ p.2.1) ∨ (p.1 = rds.length + 1 ∧ p.2.2 ≤ 56) := fun p hp ↦ by
    have := List.all_eq_true.1 hav p hp
    split at this
    · next e =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at this
      exact .inl ⟨e, this⟩
    · simpa using Or.inr (a := p.1 = 0 ∧ p.2.2 ≤ 80 ∧ ∀ q ∈ x.base ++ l', p.2.2 ≤ q.1 ∨ q.1 + 8 ≤ p.2.1) (by simpa using this)
  have hsl : ((x.B, 88) :: (rds ++ [(x.sl, 56)]))[rds.length + 1]? = some (x.sl, 56) := by simp
  refine h.step (fun q _ ↦ hm.kept_ro hwf q) (fun q hq ↦ Win.byte hwf hm hl fun p hp b n hg i _ h2 e ↦ ?_) hsub fun i hi ↦
    Win.byte hwf hm hl fun p hp b n hg j h1 h2 e ↦ ?_
  · rcases hav p hp with ⟨h0, h1, -⟩ | ⟨h0, h1⟩
    · rw [h0] at hg
      cases hg
      exact (hx.fix_off hq).1 (e ▸ hx.fr_stk (by omega))
    · rw [h0, hsl] at hg
      cases hg
      exact (hx.fix_off hq).2 (e ▸ inRange_ofNat (by omega) (by decide))
  · have hi88 : i < 88 := by
      rcases hi with hi | ⟨q, hq, h3, h4⟩
      · exact hi.2
      · have := h88 q hq
        omega
    rcases hav p hp with ⟨h0, a1, a2⟩ | ⟨h0, a1⟩
    · rw [h0] at hg
      cases hg
      have e1 := hx.fr_at hi88
      rw [e, hx.fr_at (by omega)] at e1
      rcases hi with hi | ⟨q, hq, h3, h4⟩
      · omega
      · have := a2 q hq
        omega
    · rw [h0, hsl] at hg
      cases hg
      exact hx.sl_stk (e ▸ inRange_ofNat (show j < 56 by omega) (by decide)) (hx.fr_stk hi88)

/-- A byte of the accumulator, after a walk that writes only the frame. -/
theorem slot_kept (hx : x.Ok) {m m' : MachineData} {rds : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64}
    (hwf : (wenv m ((x.B, 88) :: (rds ++ [(x.sl, 56)])) ro ret).WFRo) {S : SState}
    (hm : Match (wenv m ((x.B, 88) :: (rds ++ [(x.sl, 56)])) ro ret) S m') {lim : List (Nat × Nat × Nat)} (hl : writesWithin S lim = true)
    (h0 : lim.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 88)) = true) {q : BitVec 64} (hq : InRange x.sl 56 q) : m'.dmem.get? q = m.dmem.get? q :=
  Win.byte hwf hm hl fun p hp b n hg i _ h2 e ↦ by
    have := List.all_eq_true.1 h0 p hp
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rw [this.1] at hg
    cases hg
    exact hx.sl_stk hq (e ▸ hx.fr_stk (by omega))

omit [Kraken.Labels] in
theorem SlotIs.agree {d d' : DataMem} {u : F192Unreduced} (h : SlotIs x d u) (hs : ∀ q, InRange x.sl 56 q → d'.get? q = d.get? q) : SlotIs x d' u :=
  ⟨h.1.of_agree fun i hi ↦ by rw [add_off]; exact hs _ (inRange_ofNat (by omega) (by decide)),
    fun j hj ↦ (h.2 j hj).of_agree fun i hi ↦ by rw [add_off]; exact hs _ (inRange_ofNat (by omega) (by decide))⟩

theorem frame_known {m : MachineData} (h : rspOf m = x.B + 8#64) {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} :
    m.regs.get64 .rsp = (Sym.ptr 0 8).eval (wenv m ((x.B, 88) :: rs) ro ret) := h

/-- A frame word that the walk loads. -/
theorem Me.load {l : List (Nat × BitVec 64)} {m : MachineData} (h : Me x l m.dmem) {o : Nat} {v : BitVec 64} (hp : (o, v) ∈ x.base ++ l)
    {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} : (Sym.load 0 o 8).eval (wenv m ((x.B, 88) :: rs) ro ret) = v := by
  have w : WordAt m.dmem (x.B + BitVec.ofNat 64 o) 8 v.toNat := h.words (o, v) hp
  exact ldW (env := wenv m ((x.B, 88) :: rs) ro ret) (r := 0) (b := x.B) rfl w

/-- A word that the walk stores in its region `r`. -/
theorem stored {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {S : SState} (hm : Match (wenv m rs ro ret) S m')
    {r n : Nat} {b : BitVec 64} (hr : rs[r]? = some (b, n)) {o : Nat} {v : Sym} {a : BitVec 64} (ho : o + 8 ≤ n)
    (hf : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) (e : v.eval (wenv m rs ro ret) = a) : WordAt m'.dmem (b + BitVec.ofNat 64 o) 8 a.toNat :=
  LibcWitness.wordAt_of_write hm (r := r) (b := b) (sz := n) hr ho hf (by rw [e]; exact Nat.mod_eq_of_lt (by have := a.isLt; simpa using this))

/-! ## The values -/

omit [Kraken.Labels] in
theorem fold_none (a : F192Unreduced) (f : Nat → F192Unreduced) (s : Nat) : fold uxor a ((List.range' s 0).map f) = a := rfl

omit [Kraken.Labels] in
theorem accT_start : x.accT x.c.start = x.a0 :=
  have h : x.accT x.c.start = fold uxor x.a0 ((List.range' x.c.start (x.c.start - x.c.start)).map x.M.tv) := by rw [Cx.accT]
  h.trans ((by rw [Nat.sub_self] : _ = fold uxor x.a0 ((List.range' x.c.start 0).map x.M.tv)).trans (fold_none _ _ _))

omit [Kraken.Labels] in
theorem accS_start {i : Nat} : x.accS i (i * x.M.chunk) = x.accT i :=
  have h : x.accS i (i * x.M.chunk) = fold uxor (x.accT i) ((List.range' (i * x.M.chunk) (i * x.M.chunk - i * x.M.chunk)).map fun t ↦
      mulUnreduced (x.M.eqv t) (x.M.sumv t)) := by rw [Cx.accS]
  h.trans ((by rw [Nat.sub_self] : _ = fold uxor (x.accT i) ((List.range' (i * x.M.chunk) 0).map fun t ↦ mulUnreduced (x.M.eqv t) (x.M.sumv t))).trans
    (fold_none _ _ _))

omit [Kraken.Labels] in
/-- One step more. -/
theorem accS_succ {i t : Nat} (h : i * x.M.chunk ≤ t) : x.accS i (t + 1) = uxor (x.accS i t) (mulUnreduced (x.M.eqv t) (x.M.sumv t)) := by
  unfold Cx.accS
  rw [show t + 1 - i * x.M.chunk = t - i * x.M.chunk + 1 by omega, List.range'_concat, List.map_append, fold_append]
  simp only [fold, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  rw [show i * x.M.chunk + 1 * (t - i * x.M.chunk) = t by omega]

omit [Kraken.Labels] in
/-- A task's steps are the task. -/
theorem accS_end {i : Nat} (h : x.c.start ≤ i) : x.accS i ((i + 1) * x.M.chunk) = x.accT (i + 1) := by
  have e : (i + 1) * x.M.chunk - i * x.M.chunk = x.M.chunk := by rw [Nat.succ_mul]; omega
  rw [Cx.accS, e, fold_eq commOp_uxor]
  unfold Cx.accT
  rw [show i + 1 - x.c.start = i - x.c.start + 1 by omega, List.range'_concat, List.map_append, fold_append]
  simp only [fold, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  rw [show x.c.start + 1 * (i - x.c.start) = i by omega]
  rfl

end

end

end ProverX64V3Clmul.KeccakGkr.Value
