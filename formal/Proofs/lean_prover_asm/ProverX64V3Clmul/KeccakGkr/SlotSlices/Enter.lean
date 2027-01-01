module

public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Rows
public import Elf.X64.Sym.Div
public import ProverAsm.Runtime.X64.CallRule
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSlicesClosure0Closure1
public meta import ProverX64V3Clmul.KeccakGkr.SlotSlices.Bits
public meta import ProverX64V3Clmul.KeccakGkr.SlotSlices.Run
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `slot_slices`' task: its environment, and the way to its loops

- `TaskEnv`: what the task reads: the count of slots, the committed block, the `BitFold`'s tables, the high table.
- `Core`: the state of a task's body that every step keeps. `Core.next`.
- `set_call`, `copy_call`: the calls of `memset` and `memcpy` on the frame.
- `task_div`: the task's slot and chunk. `task_slice`: the bounds of its window of the committed block, and the columns cleared.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotSlices

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1

@[expose] public section

/-- **What a task reads**: the count `cnt` at `qc`; the steps `n` at `qn`; the committed block of `cl` words at `cp`, the bytes `cb`; the `BitFold`
at `fp` with its tables `nibs` at `nib`; the high table, `hl` elements at `ha` of the `Vec` at `hv`, the bytes `hb`. -/
structure TaskEnv where
  cnt : Nat
  n : Nat
  cl : Nat
  hl : Nat
  f40 : Nat
  f48 : Nat
  qc : BitVec 64
  qn : BitVec 64
  cp : BitVec 64
  fp : BitVec 64
  nib : BitVec 64
  hv : BitVec 64
  ha : BitVec 64
  cb : Nat → UInt8
  hb : Nat → UInt8
  nibs : Nat → Nat → Nat → UInt8

namespace TaskEnv
variable (v : TaskEnv)

def ws (E : BitVec 64) : List (BitVec 64 × Nat × Nat) :=
  [(E, 0, v.qc.toNat), (E, 8, v.cp.toNat), (E, 16, v.cl), (E, 24, v.qn.toNat), (E, 32, v.fp.toNat), (E, 40, v.hv.toNat), (v.qc, 0, v.cnt), (v.qn, 0, v.n),
    (v.fp, 32, v.nib.toNat), (v.fp, 40, v.f40), (v.fp, 48, v.f48), (v.hv, 8, v.ha.toNat), (v.hv, 16, v.hl)]

def objs (E : BitVec 64) : List (BitVec 64 × Nat) :=
  [(E, 48), (v.qc, 8), (v.qn, 8), (v.fp, 56), (v.hv, 24), (v.cp, 8 * v.cl), (v.nib, 49152), (v.ha, 24 * v.hl)]

/-- The first step of task `t`'s window in the committed block, as the code computes it. -/
def base (t : Nat) : Nat := (t % v.cnt * v.n + t / v.cnt * 256) % 2 ^ 64

/-- The bytes of the window. -/
def inp (t i : Nat) : UInt8 := v.cb (8 * v.base t + i)

/-- **What task `t` adds to the vector of the worker's slot**: to the 64 unreduced sums of its slot, the products of its chunk's high weight and the
fold of its window's columns by the low weights. -/
def delta (t i : Nat) : UInt8 :=
  if i / 3072 = t % v.cnt then prodB v.hb (t / v.cnt) (sumB v.nibs (v.inp t)) (i % 3072) else 0

end TaskEnv

/-- **The environment fits the tasks** `0` to `tasks - 1` over `slots` slots: the divisor is the slots' count, the `BitFold` is of a row of 32 bytes
(`BitFold::new` of 256 weights), and each task's weight is in the high table and its window in the committed block. No check of the code fails then. -/
structure TaskEnv.Fits (v : TaskEnv) (slots tasks : Nat) : Prop where
  cnt : v.cnt = slots
  n48 : v.f48 = 32
  n40 : v.f40 = 768
  high : ∀ t < tasks, t / v.cnt < v.hl
  win : ∀ t < tasks, t % v.cnt * v.n + t / v.cnt * 256 + 256 ≤ v.cl

/-- The byte masks of the bit transpose, in the code's order of loads. -/
def rodMasks : List (Label × List Nat) :=
  [(".LCPI256_6", [9259542123273784324, 9259542123273784581, 9259542121622700160, 9259542121639542912]),
    (".LCPI256_5", [865958317762052224, 938297386776690816, 9259433915867758720, 9259435019674353792]),
    (".LCPI256_4", [9259414047349047424, 9259415151155642496, 2168061560025546880, 2240400629040185472]),
    (".LCPI256_3", [9259542121252159616, 9259542121269002368, 9259542123273787922, 9259542123273788179]),
    (".LCPI256_2", [9259542123273783296, 9259542123273783553, 9259542121555329152, 9259542121572171904]),
    (".LCPI256_1", [576602041703497856, 648941110718136448, 9259429500641378432, 9259430604447973504]),
    (".LCPI256_0", [9259409632122667136, 9259410735929262208, 1878705283966992512, 1951044352981631104]),
    (".LCPI256_7", mask7)]

/-- **The environment in memory `d`**, in the bytes `R` that a claim reads. -/
structure TaskEnv.Ok [Kraken.Labels] (v : TaskEnv) (E : BitVec 64) (R : BitVec 64 → Prop) (d : DataMem) : Prop where
  words : ∀ p ∈ v.ws E, WordAt d (p.1 + BitVec.ofNat 64 p.2.1) 8 p.2.2 ∧ p.2.2 < 2 ^ 64
  obj : ∀ r ∈ v.objs E, Mapped d r.1 r.2 ∧ NoWrap r.1 r.2 ∧ ∀ i < r.2, R (r.1 + BitVec.ofNat 64 i)
  cbs : ∀ i < 8 * v.cl, d.get? (v.cp + BitVec.ofNat 64 i) = some (v.cb i)
  hbs : ∀ i < 24 * v.hl, d.get? (v.ha + BitVec.ofNat 64 i) = some (v.hb i)
  nibsA : ∀ e < 768, ∀ h < 2, ∀ i < 32, d.get? (v.nib + BitVec.ofNat 64 (64 * e + 32 * h + i)) = some (v.nibs e h i)
  masks : ∀ l ∈ rodMasks, (∀ j < 4, WordAt d (addrOf l.1 + BitVec.ofNat 64 (8 * j)) 8 (l.2.getD j 0)) ∧ NoWrap (addrOf l.1) 32 ∧
    (∀ i < 32, R (addrOf l.1 + BitVec.ofNat 64 i)) ∧ (addrOf l.1).toNat % 32 = 0
  low4 : d.get? (addrOf ".LCPI256_12") = some 15 ∧ R (addrOf ".LCPI256_12")

/-- The bytes that a task's body writes but for its slot's sums: the frame's, off the words that it keeps, and its callees' stack. -/
def BZ (x : Ctx) (q : BitVec 64) : Prop :=
  (∃ i, (i < 8 ∨ 48 ≤ i ∧ i < 56 ∨ 160 ≤ i ∧ i < 5328) ∧ q = x.B + BitVec.ofNat 64 i) ∨ (scratchRet x.m0 x.S q ∧ ¬ InRange x.B 5384 q)

/-- The bytes that a callee writes for the body: `n` of the frame at `o`, and its stack. -/
def LZ (x : Ctx) (o n : Nat) (q : BitVec 64) : Prop := InRange (x.B + BitVec.ofNat 64 o) n q ∨ (scratchRet x.m0 x.S q ∧ ¬ InRange x.B 5384 q)

/-- **The body of a task** at directive `i`, with R14 the number `tt`. -/
structure Core [Host] (x : Ctx) (k : Nat) (p : BitVec 64) (a : Nat → UInt8) (tt i : Nat) (st : MachineState) : Prop extends Body x k i st where
  r14 : reg st.data .r14 = BitVec.ofNat 64 tt
  r15 : reg st.data .r15 = x.B + BitVec.ofNat 64 3312
  rbp : reg st.data .rbp = x.cenv
  slots : WordAt st.data.dmem (x.B + BitVec.ofNat 64 16) 8 x.slots
  ptr : WordAt st.data.dmem (x.B + BitVec.ofNat 64 32) 8 p.toNat
  c2 : WordAt st.data.dmem (x.B + BitVec.ofNat 64 40) 8 x.c2.toNat
  mask : ∀ q ∈ masks, ∀ j < 4, WordAt st.data.dmem (x.B + BitVec.ofNat 64 (q.1 + 8 * j)) 8 q.2
  slot : SlotAt x st.data.dmem p a

/-- The ranges of the frame that a step may write. -/
def bLim (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ q.1 == 0 && (decide (q.2.2 ≤ 8) || decide (48 ≤ q.2.1) && decide (q.2.2 ≤ 56) || decide (160 ≤ q.2.1) && decide (q.2.2 ≤ 5328))

/-- The registers that a callee may change. -/
def csL : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

end

public section

variable [Host] {k : Nat} {x : Ctx} {bs : List (BitVec 64 × Nat)}

omit [Host] in
theorem Stp.mono {L M : List Reg64} {Z Y : BitVec 64 → Prop} {st st' : MachineState} (h : Stp L Z st st') (hL : ∀ r, M.contains r = false → L.contains r = false)
    (hZ : ∀ q, Z q → Y q) : Stp M Y st st' := ⟨fun r hr ↦ h.regs r (hL r hr), h.df, h.same.mono hZ, h.kept⟩

/-- What a walk over the frame keeps. -/
theorem Regs.stp (hx : x.Ok) {st st' : MachineState} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (h : Regs x bs st.data.dmem rs ro)
    {S : SState} (hm : Match (x.env st.data rs ro ret) S st'.data) {L : List Reg64} (hK : keepsR S L = true) {lim : List (Nat × Nat × Nat)}
    (hl : writesWithin S lim = true) (hb : bLim lim = true) : Stp L (BZ x) st st' := by
  refine ⟨fun r hr ↦ hm.regs r _ (keepsR_reg hK hr), hm.df, (hm.sameOutside_within (h.wf hx) hl).mono fun q hq ↦ ?_, hm.kept_ro (h.wf hx)⟩
  obtain ⟨u, hu, b, sz, hg, i, h1, h2, rfl⟩ := lim_at hq
  have := List.all_eq_true.1 hb u hu
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  rw [this.1] at hg
  cases hg
  exact .inl ⟨i, by omega, rfl⟩

omit [Host] in
/-- A step that ends with RSP where it was. -/
theorem Stp.fix_rsp {L : List Reg64} {Z : BitVec 64 → Prop} {st st' : MachineState} (h : Stp (.rsp :: L) Z st st') (hr : reg st'.data .rsp = reg st.data .rsp) :
    Stp L Z st st' := ⟨fun r hr' ↦ by
  by_cases e : r = .rsp
  · rw [e, hr]
  · refine h.regs r ?_
    rw [List.contains_cons, hr', Bool.or_false]
    revert e
    cases r <;> first | exact fun e ↦ absurd rfl e | exact fun _ ↦ rfl, h.df, h.same, h.kept⟩

/-- **A step keeps the body's state**, but for R14, which gets `tt'`. -/
theorem Core.next14 (hx : x.Ok) {p : BitVec 64} (hb : Blk x p bs) {a : Nat → UInt8} {tt tt' i i' : Nat} {st st' : MachineState} (h : Core x k p a tt i st)
    {L : List Reg64} {Z : BitVec 64 → Prop} (hs : Stp L Z st st') (hL : ([.rsp, .r15, .rbp].all fun r ↦ !L.contains r) = true)
    (hZ : ∀ q, Z q → BZ x q) (hpc : st'.pc = Host.addrOf (k + i')) (h14 : reg st'.data .r14 = BitVec.ofNat 64 tt') : Core x k p a tt' i' st' := by
  have hs := hs.mono (M := L) (fun _ h ↦ h) hZ
  have reg' : ∀ r ∈ [Reg64.rsp, .r15, .rbp], reg st'.data r = reg st.data r := fun r hr ↦ hs.regs r (by
    have := List.all_eq_true.1 hL r hr
    simpa using this)
  have fr : ∀ i, i < 5384 → (8 ≤ i ∧ i < 48 ∨ 56 ≤ i ∧ i < 160 ∨ 5328 ≤ i) → st'.data.dmem.get? (x.B + BitVec.ofNat 64 i) = st.data.dmem.get? (x.B + BitVec.ofNat 64 i) :=
    fun i hi hi' ↦ hs.same _ fun hq ↦ by
      rcases hq with ⟨j, hj, e⟩ | ⟨-, h2⟩
      · have e1 := (hx.fr_at hi).1
        rw [e, (hx.fr_at (i := j) (by omega)).1] at e1
        omega
      · exact h2 (hx.fr_at hi).2
  have w : ∀ {o v : Nat}, o + 8 ≤ 5384 → (8 ≤ o ∧ o + 8 ≤ 48 ∨ 56 ≤ o ∧ o + 8 ≤ 160) → WordAt st.data.dmem (x.B + BitVec.ofNat 64 o) 8 v →
      WordAt st'.data.dmem (x.B + BitVec.ofNat 64 o) 8 v := fun h1 h2 hw ↦ hw.of_agree fun i hi ↦ by rw [add_off]; exact fr _ (by omega) (by omega)
  have off : ∀ q, ¬ scratchRet x.m0 x.S q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hs.same q fun h ↦ hq (by
    rcases h with ⟨j, hj, rfl⟩ | ⟨h, -⟩
    · exact hx.fr_stk (hx.fr_at (by omega)).2
    · exact h)
  refine ⟨⟨hpc, (reg' _ (by simp)).trans h.rsp, hs.df.trans h.df, h.mem.step hx hs.kept hs.same fun q hq ↦ ?_⟩, h14,
    (reg' _ (by simp)).trans h.r15, (reg' _ (by simp)).trans h.rbp, w (by decide) (by decide) h.slots, w (by decide) (by decide) h.ptr,
    w (by decide) (by decide) h.c2, fun q hq j hj ↦ w ?_ ?_ (h.mask q hq j hj), h.slot.agree (fun q hq ↦ off q (hx.slot_off hq).2.1)
      fun i hi ↦ off _ (hb.off i hi).2.2.2.1⟩
  · rcases hq with ⟨j, hj, rfl⟩ | ⟨h1, h2⟩
    · exact .inl ⟨j, by omega, by omega, rfl⟩
    · exact .inr ⟨h2, fun hf ↦ (hx.fix q hf).1 h1⟩
  · have : q.1 ≤ 120 := by revert q; decide
    omega
  · have : 56 ≤ q.1 ∧ q.1 ≤ 120 := by revert q; decide
    omega

/-- **A step keeps the body's state.** -/
theorem Core.next (hx : x.Ok) {p : BitVec 64} (hb : Blk x p bs) {a : Nat → UInt8} {tt i i' : Nat} {st st' : MachineState} (h : Core x k p a tt i st)
    {L : List Reg64} {Z : BitVec 64 → Prop} (hs : Stp L Z st st') (hL : ([.rsp, .r14, .r15, .rbp].all fun r ↦ !L.contains r) = true)
    (hZ : ∀ q, Z q → BZ x q) (hpc : st'.pc = Host.addrOf (k + i')) : Core x k p a tt i' st' := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hL
  exact h.next14 hx hb hs (by simp only [List.all_cons, List.all_nil, hL.1, hL.2.2.1, hL.2.2.2]; rfl) hZ hpc ((hs.regs _ hL.2.1).trans h.r14)

/-- A byte of the frame in the range of a callee's writes. -/
theorem LZ.fr (hx : x.Ok) {o n i : Nat} (ho : o + n ≤ 5384) (hi : i < 5384) (h : LZ x o n (x.B + BitVec.ofNat 64 i)) : o ≤ i ∧ i < o + n :=
  h.elim (fun h ↦ (fr_in hx.fr_nw ho hi).1 h) fun h ↦ absurd (hx.fr_at hi).2 h.2

theorem LZ.bz (hx : x.Ok) {o n : Nat} (h1 : 160 ≤ o) (h2 : o + n ≤ 5328) {q : BitVec 64} (h : LZ x o n q) : BZ x q := h.imp (fun h ↦ by
  have hn : NoWrap (x.B + BitVec.ofNat 64 o) n := by
    have := hx.fr_nw
    unfold NoWrap at this ⊢
    rw [Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  obtain ⟨u, hu, rfl⟩ := addr_of_range ((Sym.inRange_iff hn).1 h).1 ((Sym.inRange_iff hn).1 h).2
  exact ⟨o + u, by omega, add_off _ _ _⟩) id

/-- **A call of `memset` on the frame**, from `st1`, reached from `st`. -/
theorem set_call (hx : x.Ok) {o n i' : Nat} {st st1 : MachineState} (hmem : Mem x st.data.dmem) {L M : List Reg64} {Z : BitVec 64 → Prop}
    (hs : Stp (.rsp :: L) Z st st1) (hM : ∀ r, M.contains r = false → (Reg64.rsp :: L).contains r = false ∧ calleeSaved r = true ∨ r = .rsp)
    (ho : 160 ≤ o) (hn : 0 < n) (hon : o + n ≤ 5328) (hrsp0 : reg st.data .rsp = x.B + 8#64) (hdf : st.data.df = false)
    (hpc : st1.pc = Kraken.label! "memset") (hret : retOf st1.data = Host.addrOf (k + i')) (hrsp : rspOf st1.data = x.B)
    (hrdi : reg st1.data .rdi = x.B + BitVec.ofNat 64 o) (hrsi : reg st1.data .rsi = 0) (hrdx : reg st1.data .rdx = BitVec.ofNat 64 n) {P : MachineState → Prop}
    (cont : ∀ st2, st2.pc = Host.addrOf (k + i') → Stp M (fun q ↦ Z q ∨ LZ x o n q) st st2 → (∀ i < n, st2.data.dmem.get? (x.B + BitVec.ofNat 64 (o + i)) = some 0) →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) → Eventually (x.tr bs) P st2) : Eventually (x.tr bs) P st1 := by
  have hB := hx.fr_nw
  unfold NoWrap at hB
  have hnw : NoWrap (x.B + BitVec.ofNat 64 o) n := by unfold NoWrap; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
  have inF : ∀ q, InRange (x.B + BitVec.ofNat 64 o) n q → InRange x.B 5384 q := fun q hq ↦ by
    obtain ⟨u, hu, rfl⟩ := addr_of_range ((Sym.inRange_iff hnw).1 hq).1 ((Sym.inRange_iff hnw).1 hq).2
    rw [add_off]; exact (hx.fr_at (by omega)).2
  refine hx.memset hpc hrsp (hs.df.trans hdf) hrdi hrsi (n := n) (by rw [hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) (fun q hq ↦ hs.kept _ (hmem.stk q hq))
    (fun i hi ↦ by rw [add_off]; exact hs.kept _ (hmem.fr _ (by omega))) hnw (.inr (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega))
    (fun q hq ↦ .inr (.inl (hx.fr_stk (inF q hq)))) fun st2 h1 h2 h3 h4 h5 h6 h7 ↦ cont st2 (h1.trans hret) ⟨fun r hr ↦ ?_, h4.trans hdf.symm, fun q hq ↦ ?_, fun q hq ↦ h7 q (hs.kept q hq)⟩
      (fun i hi ↦ ?_) h3
  · rcases hM r hr with ⟨h, h'⟩ | rfl
    · exact (h3 r h').trans (hs.regs r h)
    · exact h2.trans hrsp0.symm
  · obtain ⟨hq1, hq2⟩ := not_or.1 hq
    exact (h6 q fun h ↦ hq2 (h.imp id fun h ↦ hx.low hrsp h)).trans (hs.same q hq1)
  · rw [← add_off]
    exact h5 i hi fun h ↦ (hx.low hrsp h).2 (inF _ (inRange_ofNat hi (by omega)))

/-- **A call of `memcpy` inside the frame.** -/
theorem copy_call (hx : x.Ok) {o o' n i' : Nat} {st st1 : MachineState} (hmem : Mem x st.data.dmem) {L M : List Reg64} {Z : BitVec 64 → Prop}
    (hs : Stp (.rsp :: L) Z st st1) (hM : ∀ r, M.contains r = false → (Reg64.rsp :: L).contains r = false ∧ calleeSaved r = true ∨ r = .rsp)
    (ho : 160 ≤ o) (hn : 0 < n) (hon : o + n ≤ o') (hon' : o' + n ≤ 5328) (hrsp0 : reg st.data .rsp = x.B + 8#64) (hdf : st.data.df = false)
    (hpc : st1.pc = Kraken.label! "memcpy") (hret : retOf st1.data = Host.addrOf (k + i')) (hrsp : rspOf st1.data = x.B)
    (hrdi : reg st1.data .rdi = x.B + BitVec.ofNat 64 o) (hrsi : reg st1.data .rsi = x.B + BitVec.ofNat 64 o') (hrdx : reg st1.data .rdx = BitVec.ofNat 64 n)
    {P : MachineState → Prop}
    (cont : ∀ st2, st2.pc = Host.addrOf (k + i') → Stp M (fun q ↦ Z q ∨ LZ x o n q) st st2 →
      (∀ i < n, st2.data.dmem.get? (x.B + BitVec.ofNat 64 (o + i)) = st1.data.dmem.get? (x.B + BitVec.ofNat 64 (o' + i))) →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) → Eventually (x.tr bs) P st2) : Eventually (x.tr bs) P st1 := by
  have hB := hx.fr_nw
  unfold NoWrap at hB
  have nw : ∀ o, o + n ≤ 5328 → NoWrap (x.B + BitVec.ofNat 64 o) n := fun o ho ↦ by unfold NoWrap; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
  have inF : ∀ o, o + n ≤ 5328 → ∀ q, InRange (x.B + BitVec.ofNat 64 o) n q → InRange x.B 5384 q := fun o ho q hq ↦ by
    obtain ⟨u, hu, rfl⟩ := addr_of_range ((Sym.inRange_iff (nw o ho)).1 hq).1 ((Sym.inRange_iff (nw o ho)).1 hq).2
    rw [add_off]; exact (hx.fr_at (by omega)).2
  have hstk : ∀ q, scratchRet x.m0 x.S q → (st1.data.dmem.get? q).isSome := fun q hq ↦ hs.kept _ (hmem.stk q hq)
  have H := hx.heapCall hrsp (hx.rule hrsp (hs.df.trans hdf)) hstk
  have hst : StackOk st1.data 0 := by
    obtain ⟨-, h1, h2⟩ := H.stack
    refine ⟨Nat.zero_le _, h1, fun i hi ↦ ?_⟩
    have := hstk _ (hx.fr_stk (hx.fr_at (i := i) (by omega)).2)
    rwa [← hrsp, show rspOf st1.data = rspOf st1.data - BitVec.ofNat 64 0 by simp] at this
  have hN : (reg st1.data .rdx).toNat = n := by rw [hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have map : ∀ o, o + n ≤ 5328 → Mapped st1.data.dmem (x.B + BitVec.ofNat 64 o) n := fun o ho i hi ↦ by rw [add_off]; exact hs.kept _ (hmem.fr _ (by omega))
  refine .step _ _ (.inr (.inl ⟨x.S', hx.budget, hpc, ?_, H.stack, .loose H.df, ?_, ?_, fun st2 h ↦ h⟩)) ?_
  · unfold MemcpyPre
    simp only [hN, hrdi, hrsi, hrsp]
    have e1 := Sym.toNat_add_ofNat x.B o (by omega)
    have e2 := Sym.toNat_add_ofNat x.B o' (by omega)
    refine ⟨hst, map _ (by omega), map _ (by omega), nw _ (by omega), nw _ (by omega), ?_, ?_⟩ <;> unfold Apart <;> omega
  · intro q hq
    rw [hN, hrsi] at hq
    exact .inr (.inr (.inl (hq.elim (fun hq ↦ hx.fr_stk (inF _ hon' q hq)) (H.sub q))))
  · intro q hq
    rw [hN, hrdi] at hq
    exact .inr (.inl (hq.elim (fun hq ↦ hx.fr_stk (inF _ (by omega) q hq)) fun h ↦ (hx.low hrsp h).1))
  rintro st2 ⟨h1, h2, ⟨⟨d, ⟨-, hb, hs', hsv⟩, hd⟩, hk⟩, h3⟩
  rw [hN, hrdi] at hs'
  rw [hrdi, hrsi, hN] at hb
  refine cont st2 (h1.trans hret) ⟨fun r hr ↦ ?_, h3.trans hdf.symm, fun q hq ↦ ?_, fun q hq ↦ hk q (hs.kept q hq)⟩ (fun i hi ↦ ?_) hsv.1
  · rcases hM r hr with ⟨h, h'⟩ | rfl
    · exact (hsv.1 r h').trans (hs.regs r h)
    · exact (h2.trans (by rw [hrsp])).trans hrsp0.symm
  · obtain ⟨hq1, hq2⟩ := not_or.1 hq
    exact ((hd q fun h ↦ hq2 (.inr (hx.low hrsp h))).trans (hs' q fun h ↦ hq2 (.inl h))).trans (hs.same q hq1)
  · have hbi := hb i (by simp [NativeRustcX64.bytesOf]; exact hi)
    rw [← add_off, hd _ fun h ↦ (hx.low hrsp h).2 (inF _ (by omega) _ (inRange_ofNat hi (by omega)))]
    have : (st1.data.dmem.get? (x.B + BitVec.ofNat 64 (o' + i))).isSome := by have := map o' hon' i hi; rwa [add_off] at this
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 this
    rw [hbi, hy]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    rw [add_off, hy]
    rfl

end

end ProverX64V3Clmul.KeccakGkr.SlotSlices
