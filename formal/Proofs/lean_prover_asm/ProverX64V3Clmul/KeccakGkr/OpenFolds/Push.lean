module

public import ProverX64V3Clmul.KeccakGkr.OpenFolds.Ctx
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure0
public meta import ProverX64V3Clmul.KeccakGkr.OpenFolds.Walks
import ProverAsm.Heavy

/-!
# `step_sums`' folds: the row of a group

The row of group `t` is collected in a vector: `64` elements of each slot, from the weights. The vector has space for `64` elements and doubles
(`realloc`) when it is full.

- `Vk`: the vector's block with its first elements, and the bytes that the claim held before the task as they were.
- `Lp`: the loop's registers with `i` elements in the vector and `c` slots taken; `AtPush` (its head), `AtEl` (an element to load), `AtTmp` (the
  element in the frame), `AtFull` (the row is complete).
- `push_step`, `el_step`, `store_step`: the passes; `grow`: the call of `realloc`; `push_go`: the loop, to the complete row.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFolds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure0
open ProverX64V3Clmul.BitFold (inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (WinOk Wins RegOk wenv ldW ld at0 ptr0 add_off apart_of_off ofNat_inj)

@[expose] public section

/-- The slots of group `t`. -/
def Lay.m (y : Lay) (t : Nat) : Nat := (y.sl t).length

/-- Byte `u` of group `t`'s row. -/
def Lay.rb (y : Lay) (t u : Nat) : UInt8 := eB (y.el t (u / 24)) (u % 24)

/-- The place after `z` elements of slot `c`'s chunk of the weights. -/
def Lay.chA (y : Lay) (t c z : Nat) : BitVec 64 := y.wp + BitVec.ofNat 64 (24 * (64 * y.slot t c + z))

/-- The next slot's place. -/
def Lay.nxt (y : Lay) (t c : Nat) : BitVec 64 := y.sp t + BitVec.ofNat 64 (8 * c)

/-- The words that a task adds to the frame. -/
def taskL (x : Ctx) (t : Nat) : List (Nat × BitVec 64) := [(80, x.y.buf), (40, BitVec.ofNat 64 t), (88, x.y.wa)]

/-- `1 / 3`, modulo `2 ^ 64`. -/
def third : BitVec 64 := 12297829382473034411#64

/-- **The row's vector**: the block of `cap` elements at `V`, off the bytes that the claim had with the blocks `bs0`; it holds the first `i`
elements of group `t`'s row; and those bytes, where they are data memory, are as in `d0`. -/
structure Vk [Kraken.Labels] (x : Ctx) (bs0 : List (BitVec 64 × Nat)) (d0 : DataMem) (t : Nat) (V : BitVec 64) (cap i : Nat) (d : DataMem) : Prop where
  nw : NoWrap V (24 * cap)
  off : ∀ u < 24 * cap, ¬ AllocRd x.S x.R x.W x.m0 bs0 (V + BitVec.ofNat 64 u)
  map : Mapped d V (24 * cap)
  bytes : ∀ u < 24 * i, d.get? (V + BitVec.ofNat 64 u) = some (x.y.rb t u)
  kp : ∀ q, AllocRd x.S x.R x.W x.m0 bs0 q → ¬ scratchRet x.m0 x.S q → (d0.get? q).isSome → d.get? q = d0.get? q

/-- The loop at directive `p`, with `i` elements in the vector of `64 2^j`, `c` slots taken. -/
structure Lp [Host] (x : Ctx) (k p : Nat) (bs0 : List (BitVec 64 × Nat)) (d0 : DataMem) (t : Nat) (V : BitVec 64) (j i c : Nat) (st : MachineState) : Prop
    extends At x k p ((24, x.y.nxt t c) :: taskL x t) st where
  vk : Vk x bs0 d0 t V (64 * 2 ^ j) i st.data.dmem
  rbx : reg st.data .rbx = BitVec.ofNat 64 i
  rax : reg st.data .rax = V
  r13 : reg st.data .r13 = V
  r11 : reg st.data .r11 = BitVec.ofNat 64 (24 * (i - 1))
  r15 : reg st.data .r15 = BitVec.ofNat 64 (64 * 2 ^ j)
  r9 : reg st.data .r9 = x.y.nxt t (x.y.m t)
  r12 : reg st.data .r12 = third
  rdx : reg st.data .rdx = x.y.chA t (c - 1) 64
  i1 : 1 ≤ i
  ile : i ≤ 64 * x.y.m t
  cap : i ≤ 64 * 2 ^ j
  jle : j ≤ Nat.clog 2 (x.y.m t)
  c1 : 1 ≤ c
  cle : c ≤ x.y.m t

/-- The head of the loop. -/
structure AtPush [Host] (x : Ctx) (k : Nat) (bs0 : List (BitVec 64 × Nat)) (d0 : DataMem) (t : Nat) (V : BitVec 64) (j i : Nat) (st : MachineState) : Prop where
  lp : Lp x k 84 bs0 d0 t V j i ((i - 1) / 64 + 1) st
  r14 : reg st.data .r14 = x.y.chA t ((i - 1) / 64) ((i - 1) % 64 + 1)

/-- Element `i` is next. -/
structure AtEl [Host] (x : Ctx) (k : Nat) (bs0 : List (BitVec 64 × Nat)) (d0 : DataMem) (t : Nat) (V : BitVec 64) (j i : Nat) (st : MachineState) : Prop where
  lp : Lp x k 106 bs0 d0 t V j i (i / 64 + 1) st
  r14 : reg st.data .r14 = x.y.elA t i

/-- Element `i` is in the frame. -/
structure AtTmp [Host] (x : Ctx) (k p : Nat) (bs0 : List (BitVec 64 × Nat)) (d0 : DataMem) (t : Nat) (V : BitVec 64) (j i : Nat) (st : MachineState) : Prop where
  lp : Lp x k p bs0 d0 t V j i (i / 64 + 1) st
  r14 : reg st.data .r14 = x.y.elA t i + BitVec.ofNat 64 24
  tmp : ∀ o < 24, st.data.dmem.get? (x.B + BitVec.ofNat 64 (104 + o)) = some (eB (x.y.el t i) o)

/-- The row is complete. -/
structure AtFull [Host] (x : Ctx) (k : Nat) (bs0 : List (BitVec 64 × Nat)) (d0 : DataMem) (t : Nat) (V : BitVec 64) (j : Nat) (st : MachineState) : Prop
    extends At x k 171 (taskL x t) st where
  vk : Vk x bs0 d0 t V (64 * 2 ^ j) (64 * x.y.m t) st.data.dmem
  rbx : reg st.data .rbx = BitVec.ofNat 64 (64 * x.y.m t)
  r13 : reg st.data .r13 = V
  r15 : reg st.data .r15 = BitVec.ofNat 64 (64 * 2 ^ j)
  r12 : reg st.data .r12 = third
  cap : 64 * x.y.m t ≤ 64 * 2 ^ j

end

sym_walk w84 := run code jt [90, 106, 171] 84 frS
sym_walk w90 := run code jt [106, 195, 199] 90 s90

public section

section
variable [Kraken.Labels] {x : Ctx} {bs0 : List (BitVec 64 × Nat)} {d0 : DataMem} {t : Nat} {V : BitVec 64} {cap i : Nat}

/-- The vector is off the stack. -/
theorem Vk.stk {d : DataMem} (h : Vk x bs0 d0 t V cap i d) {u : Nat} (hu : u < 24 * cap) : ¬ scratchRet x.m0 x.S (V + BitVec.ofNat 64 u) := fun hs ↦
  h.off u hu (.inr (.inr (.inl hs)))

/-- The vector after a change of the stack alone. -/
theorem Vk.frame {d d' : DataMem} (h : Vk x bs0 d0 t V cap i d) (hi : i ≤ cap) (hs : ∀ q, ¬ scratchRet x.m0 x.S q → d'.get? q = d.get? q) : Vk x bs0 d0 t V cap i d' :=
  ⟨h.nw, h.off, fun u hu ↦ by rw [hs _ (h.stk hu)]; exact h.map u hu, fun u hu ↦ (hs _ (h.stk (by omega))).trans (h.bytes u hu),
    fun q hq hn hm ↦ (hs q hn).trans (h.kp q hq hn hm)⟩

/-- The vector after a call of the allocator. -/
theorem Vk.back (hx : x.Ok) {st st' : MachineState} (h : Vk x bs0 d0 t V cap i st.data.dmem) (hrsp : rspOf st.data = x.B)
    {bs : List (BitVec 64 × Nat)} (hb : (V, 24 * cap) ∈ bs) (hi : i ≤ cap) (hs : ∀ b ∈ bs0, b ∈ bs)
    (hc : CallBack x.S x.S' x.R x.W x.m0 bs (fun _ ↦ False) st st') : Vk x bs0 d0 t V cap i st'.data.dmem := by
  obtain ⟨-, -, -, h3⟩ := hx.B_toNat
  have low : ∀ q, ¬ scratchRet x.m0 x.S q → ¬ scratch st.data x.S' q := fun q hq hs ↦ hq (hx.low hrsp (by omega) (LibcWitness.scratch_scratchRet hs)).1
  have hv : ∀ u < 24 * cap, AllocRd x.S x.R x.W x.m0 bs (V + BitVec.ofNat 64 u) := fun u hu ↦ .inr (.inr (.inr (.inr ⟨_, hb, inRange_of_lt _ hu⟩)))
  exact ⟨h.nw, h.off, fun u hu ↦ hc.mapped _ (hv u hu) (h.map u hu), fun u hu ↦ (hc.mem _ (hv u (by omega)) (low _ (h.stk (by omega))) id).trans (h.bytes u hu),
    fun q hq hn hm ↦ (hc.mem q (hq.more hs) (low q hn) id).trans (h.kp q hq hn hm)⟩

omit [Kraken.Labels] in
theorem tri8 (n : Nat) : (BitVec.ofNat 64 n + BitVec.ofNat 64 n * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = BitVec.ofNat 64 (24 * n) := by
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1
  omega

omit [Kraken.Labels] in
theorem shl6 (n : Nat) : BitVec.ofNat 64 n <<< 6 = BitVec.ofNat 64 (64 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

omit [Kraken.Labels] in
/-- **The checks of a slot's chunk pass** for a slot whose 64 weights are among the `n`: `a` the weights' length, `b` the slot. -/
theorem chunk_ok [Kraken.Labels] {env : Env} {a b : Sym} {n s : Nat} (ha : a.eval env = BitVec.ofNat 64 n) (hb : b.eval env = BitVec.ofNat 64 s)
    (h : 64 * s + 64 ≤ n) (hn : n < 2 ^ 64) : (SBool.cmp .ult .W64 a (.bin .shl .W64 b (.lit 6))).eval env = false ∧
      (SBool.or (.cmp .ult .W64 (.bin .sub .W64 a (.bin .shl .W64 b (.lit 6))) (.lit 63))
        (.cmp .eq .W64 (.bin .sub .W64 a (.bin .shl .W64 b (.lit 6))) (.lit 63))).eval env = false := by
  have e1 : (Sym.bin .shl .W64 b (.lit 6)).eval env = BitVec.ofNat 64 (64 * s) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hb, NativeRustcX64.Sym.shiftCount_lit .W64 6 (by decide)]
    exact shl6 s
  have e2 : (Sym.bin .sub .W64 a (.bin .shl .W64 b (.lit 6))).eval env = BitVec.ofNat 64 (n - 64 * s) := by
    rw [Sym.eval, ha, e1]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show Width.W64.bits = 64 from rfl]
    omega
  constructor
  · show CmpOp.apply .ult .W64 (a.eval env) ((Sym.bin .shl .W64 b (.lit 6)).eval env) = false
    rw [ha, e1]
    simp only [CmpOp.apply, low_W64, BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat]
    rw [show Width.W64.bits = 64 from rfl, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]
    omega
  · show (CmpOp.apply .ult .W64 ((Sym.bin .sub .W64 a (.bin .shl .W64 b (.lit 6))).eval env) (BitVec.ofNat 64 63) ||
      CmpOp.apply .eq .W64 ((Sym.bin .sub .W64 a (.bin .shl .W64 b (.lit 6))).eval env) (BitVec.ofNat 64 63)) = false
    rw [e2, Bool.or_eq_false_iff]
    refine ⟨?_, ?_⟩
    · simp only [CmpOp.apply, low_W64, BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat]
      rw [show Width.W64.bits = 64 from rfl, Nat.mod_eq_of_lt (show n - 64 * s < 2 ^ 64 by omega)]
      omega
    · simp only [CmpOp.apply, low_W64, beq_eq_false_iff_ne]
      exact fun e ↦ absurd (ofNat_inj (by omega) (by decide) e) (by omega)

/-- The weights' length is a word. -/
theorem wt_lt (hx : x.Ok) : x.y.wt.size < 2 ^ 64 := by
  have := hx.lay.wt.1
  unfold NoWrap at this
  omega

/-- Element `i` of the row is a region that the claim only reads. -/
theorem elR (hx : x.Ok) {l : List (Nat × BitVec 64)} {d : DataMem} (h : Fm x l d) {bs : List (BitVec 64 × Nat)} (ht : t < x.y.gs.length) (hi : i < 64 * x.y.m t) :
    RegOk x.w bs d (x.y.elA t i, 24) ∧ ∀ o < 24, d.get? (x.y.elA t i + BitVec.ofNat 64 o) = some (eB (x.y.el t i) o) := by
  obtain ⟨h1, h2⟩ := hx.lay.wt
  have hs := hx.lay.fit t ht (i / 64) (by unfold Lay.m at hi; omega)
  have hlt : 64 * x.y.slot t (i / 64) + i % 64 < x.y.wt.size := by omega
  have hb : ∀ o < 24, x.m0.dmem.get? (x.y.elA t i + BitVec.ofNat 64 o) = some (eB (x.y.el t i) o) ∧ x.R (x.y.elA t i + BitVec.ofNat 64 o) := fun o ho ↦ by
    have := h2 _ hlt o ho
    rw [← add_off] at this
    exact this
  refine ⟨hx.fixR h (by decide) (fun o ho ↦ by rw [(hb o ho).1]; rfl) ?_ fun o ho ↦ .inl (hb o ho).2, fun o ho ↦ (h.fix _ (.inl (hb o ho).2)).trans (hb o ho).1⟩
  unfold NoWrap at *
  unfold Lay.elA
  rw [Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- Places in a chunk are different. -/
theorem chA_inj (hx : x.Ok) (ht : t < x.y.gs.length) {c z z' : Nat} (hc : c < x.y.m t) (hz : z ≤ 64) (hz' : z' ≤ 64) (e : x.y.chA t c z = x.y.chA t c z') : z = z' := by
  have h1 := hx.lay.wt.1
  have hs := hx.lay.fit t ht c hc
  unfold NoWrap at h1
  have := ofNat_inj (by omega) (by omega) (BitVec.add_right_inj _ |>.1 e)
  omega

/-- The slots' places are different. -/
theorem nxt_inj (hx : x.Ok) (ht : t < x.y.gs.length) {c c' : Nat} (h1 : 1 ≤ c) (h1' : 1 ≤ c') (hc : c ≤ x.y.m t) (hc' : c' ≤ x.y.m t)
    (e : x.y.nxt t c = x.y.nxt t c') : c = c' := by
  have h2 := (hx.lay.slots t ht).1
  have h3 : (x.y.sl t).length = x.y.m t := rfl
  unfold NoWrap at h2
  have := congrArg BitVec.toNat (BitVec.add_right_inj _ |>.1 e)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  omega

end

section
variable [Host] {k : Nat} {x : Ctx} {bs bs0 : List (BitVec 64 × Nat)} {d0 : DataMem} {t : Nat} {V : BitVec 64} {j i c : Nat}

/-- A walk that writes only the frame keeps the bytes off the stack. -/
theorem Wins.off (hx : x.Ok) {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (h : Wins x.w bs m.dmem ((x.B, 216) :: rs) ro)
    {S : SState} (hm : Match (wenv m ((x.B, 216) :: rs) ro ret) S m') (hl : writesWithin S [(0, 0, 216)] = true) {q : BitVec 64} (hq : ¬ scratchRet x.m0 x.S q) :
    m'.dmem.get? q = m.dmem.get? q :=
  Wins.byte h hm hl fun p hp b n hg i _ h2 e ↦ by
    cases List.mem_singleton.1 hp
    cases hg
    exact hq (e ▸ hx.fr_stk h2)

/-- The loop after a walk that writes only the frame, below its words, and keeps the loop's registers. -/
theorem Lp.walk (hx : x.Ok) {p p' : Nat} {st st' : MachineState} (h : Lp x k p bs0 d0 t V j i c st) {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64}
    (hw : Wins x.w bs st.data.dmem ((x.B, 216) :: rs) ro) {S : SState} (hm : Match (wenv st.data ((x.B, 216) :: rs) ro ret) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + p')) (hl : writesWithin S [(0, 104, 128)] = true)
    (hr : ([.rbx, .rax, .r13, .r11, .r15, .r9, .r12, .rdx] : List Reg64).all (fun r ↦ S.reg r == some (.reg r)) = true) (hsp : S.reg .rsp = some (.ptr 0 8)) :
    Lp x k p' bs0 d0 t V j i c st' := by
  have hr : ∀ r ∈ ([.rbx, .rax, .r13, .r11, .r15, .r9, .r12, .rdx] : List Reg64), reg st'.data r = reg st.data r := fun r hr' ↦
    hm.regs r _ (beq_iff_eq.1 (List.all_eq_true.1 hr r hr'))
  refine {
    pc := hpc, rsp := hm.regs .rsp _ hsp, df := hm.df.trans h.df, mem := ?_, vk := ?_, rbx := (hr _ (by simp)).trans h.rbx, rax := (hr _ (by simp)).trans h.rax,
    r13 := (hr _ (by simp)).trans h.r13, r11 := (hr _ (by simp)).trans h.r11, r15 := (hr _ (by simp)).trans h.r15, r9 := (hr _ (by simp)).trans h.r9,
    r12 := (hr _ (by simp)).trans h.r12, rdx := (hr _ (by simp)).trans h.rdx, i1 := h.i1, ile := h.ile, cap := h.cap, jle := h.jle, c1 := h.c1, cle := h.cle }
  · exact h.mem.walk hx hw hm hl (fun _ h ↦ h) rfl fun p hp h0 ↦ absurd (by cases List.mem_singleton.1 hp; rfl) h0
  · refine h.vk.frame h.cap fun q hq ↦ Wins.byte hw hm hl fun p hp b n hg i _ h2 e ↦ ?_
    cases List.mem_singleton.1 hp
    cases hg
    exact hq (e ▸ hx.fr_stk (by have : i < 128 := h2; omega))

/-- The frame's match, for the walks of the frame alone. -/
theorem frMatch {st : MachineState} (h : rspOf st.data = x.B + 8#64) {ret : BitVec 64} : Match (wenv st.data [(x.B, 216)] [] ret) frS st.data :=
  match_ofMachine_ro (ro := []) ⟨rfl, trivial⟩ ⟨frame_known h, trivial⟩ trivial trivial trivial

theorem winsFr (hx : x.Ok) {d : DataMem} {l : List (Nat × BitVec 64)} (h : Fm x l d) : Wins x.w bs d [(x.B, 216)] [] :=
  winsRo hx h (rs := []) (fun _ h ↦ absurd h List.not_mem_nil) rfl

/-- **The next slot's chunk.** -/
theorem slot_step (hx : x.Ok) (hp : Placed code k) (ht : t < x.y.gs.length) {st : MachineState} (h : Lp x k 90 bs0 d0 t V j i (i / 64) st) (hz : i % 64 = 0)
    (hlt : i < 64 * x.y.m t) (hr8 : reg st.data .r8 = x.y.nxt t (i / 64)) : Eventually (x.w.tr bs) (AtEl x k bs0 d0 t V j i) st := by
  have hc : i / 64 < x.y.m t := by omega
  obtain ⟨s1, s2⟩ := hx.lay.slots t ht
  obtain ⟨s3, s4⟩ := s2 (i / 64) hc
  have hfit := hx.lay.fit t ht (i / 64) hc
  have hwt := hx.lay.wt.1
  have hm' : (x.y.sl t).length = x.y.m t := rfl
  have R1 : RegOk x.w bs st.data.dmem (x.y.nxt t (i / 64), 8) := hx.fixR h.mem (by decide) s3.1 (by
    unfold NoWrap at s1 ⊢
    unfold Lay.nxt
    rw [Sym.toNat_add_ofNat _ _ (by omega)]
    omega) fun u hu ↦ .inl (s4 u hu)
  have R2 : RegOk x.w bs st.data.dmem (x.y.wa, 16) := hx.objR h.mem (by simp [Lay.objs])
  have W : Wins x.w bs st.data.dmem [(x.B, 216), (x.y.nxt t (i / 64), 8), (x.y.wa, 16)] [1, 2] := winsRo hx h.mem (by simpa using ⟨R1, R2⟩) rfl
  generalize hE : wenv st.data [(x.B, 216), (x.y.nxt t (i / 64), 8), (x.y.wa, 16)] [1, 2] 0 = E
  have l1 : (Sym.load 1 0 8).eval E = BitVec.ofNat 64 (x.y.slot t (i / 64)) := by
    subst hE; exact ld rfl (at0 (s3.of_agree fun u hu ↦ h.mem.fix _ (.inl (s4 u hu))))
  have l2 : (Sym.load 2 0 8).eval E = x.y.wp := by subst hE; exact ldW rfl (hx.word h.mem (a := x.y.wa) (v := x.y.wp.toNat) (n := 16) (by simp [Lay.ws]) (by simp [Lay.objs]) (by decide))
  have l4 : (Sym.load 2 8 8).eval E = BitVec.ofNat 64 x.y.wt.size := by
    subst hE; exact ld rfl (hx.word h.mem (a := x.y.wa) (v := x.y.wt.size) (n := 16) (by simp [Lay.ws]) (by simp [Lay.objs]) (by decide))
  obtain ⟨ck1, ck2⟩ := chunk_ok l4 l1 hfit (wt_lt hx)
  have l3 : (Sym.load 0 88 8).eval E = x.y.wa := by subst hE; exact h.mem.load (by simp [taskL])
  have hm : Match E s90 st.data := by
    have a1 : (Sym.load 0 88 8).eval E = E.base 2 + BitVec.ofInt 64 0 := l3.trans (by subst hE; exact (ptr0 _).symm)
    subst hE
    exact match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨frame_known h.rsp, hr8.trans (ptr0 _).symm, trivial⟩ trivial trivial ⟨a1, trivial⟩
  refine W.walk hp w90 (ret := 0) h.pc (hE ▸ hm) ⟨trivial, trivial, trivial, trivial⟩ ?_
  rw [hE]
  refine ⟨fun s ⟨_, c1, _⟩ ↦ absurd (ck1.symm.trans c1.1) Bool.false_ne_true, fun s ⟨_, c1, _⟩ ↦ absurd (ck2.symm.trans c1.1) Bool.false_ne_true,
    fun s ⟨h1, _, h3⟩ ↦ .done _ ?_, trivial⟩
  have ech : ∀ z, x.y.wp + (BitVec.ofNat 64 (x.y.slot t (i / 64)) <<< 6 + BitVec.ofNat 64 (x.y.slot t (i / 64)) <<< 6 * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 +
      BitVec.ofNat 64 (24 * z) = x.y.chA t (i / 64) z := fun z ↦ by
    rw [shl6, tri8, add_off]; unfold Lay.chA; congr 2; omega
  have ev : (add64 (.load 2 0 8) (mulL (tri (.bin .shl .W64 (.load 1 0 8) (.lit 6))) 8)).eval E = x.y.chA t (i / 64) 0 := by
    have l1' : E.load 1 0 8 = BitVec.ofNat 64 (x.y.slot t (i / 64)) := l1
    have l2' : E.load 2 0 8 = x.y.wp := l2
    simp only [add64, mulL, tri, Sym.eval, BinOp.apply, low_W64, ext_W64, l1', l2', NativeRustcX64.Sym.shiftCount_lit .W64 6 (by decide)]
    have := ech 0
    rwa [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have edx : reg s.data .rdx = x.y.chA t (i / 64) 64 := by
    refine (h1.regs .rdx (.bin .add .W64 (.lit 1536) (add64 (.load 2 0 8) (mulL (tri (.bin .shl .W64 (.load 1 0 8) (.lit 6))) 8))) (by decide +kernel)).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at ev ⊢
    rw [ev, BitVec.add_comm]
    unfold Lay.chA
    rw [add_off]
    exact congrArg (x.y.wp + BitVec.ofNat 64 ·) (by omega)
  have e14 : reg s.data .r14 = x.y.elA t i := by
    refine ((h1.regs .r14 (add64 (.load 2 0 8) (mulL (tri (.bin .shl .W64 (.load 1 0 8) (.lit 6))) 8)) (by decide +kernel)).trans ev).trans ?_
    unfold Lay.chA Lay.elA
    rw [hz]
  have ew : (Sym.ptr 1 8).eval E = x.y.nxt t (i / 64 + 1) := by
    subst hE
    show x.y.nxt t (i / 64) + BitVec.ofNat 64 8 = _
    unfold Lay.nxt
    rw [add_off]
    rfl
  subst hE
  refine ⟨{
      pc := h3, rsp := h1.regs .rsp (.ptr 0 8) (by decide +kernel), df := h1.df.trans h.df, mem := ?_, vk := ?_,
      rbx := (h1.regs .rbx (.reg .rbx) (by decide +kernel)).trans h.rbx, rax := (h1.regs .rax (.reg .rax) (by decide +kernel)).trans h.rax,
      r13 := (h1.regs .r13 (.reg .r13) (by decide +kernel)).trans h.r13, r11 := (h1.regs .r11 (.reg .r11) (by decide +kernel)).trans h.r11,
      r15 := (h1.regs .r15 (.reg .r15) (by decide +kernel)).trans h.r15, r9 := (h1.regs .r9 (.reg .r9) (by decide +kernel)).trans h.r9,
      r12 := (h1.regs .r12 (.reg .r12) (by decide +kernel)).trans h.r12, rdx := edx, i1 := h.i1, ile := h.ile, cap := h.cap, jle := h.jle,
      c1 := Nat.succ_pos _, cle := hc }, e14⟩
  · exact (h.mem.walk hx W h1 (lim := [(0, 24, 32)]) (by decide +kernel) (l' := taskL x t) (fun _ h ↦ List.mem_cons_of_mem _ h) rfl
      fun p hp h0 ↦ absurd (by cases List.mem_singleton.1 hp; rfl) h0).cons (stored h1 (by decide) (by decide +kernel) ew)
  · exact h.vk.frame h.cap fun q hq ↦ Wins.off hx W h1 (by decide +kernel) hq

/-- **The head of the loop**: the row is complete, or the next element is in the current chunk or in the next slot's. -/
theorem push_step (hx : x.Ok) (hp : Placed code k) (ht : t < x.y.gs.length) {st : MachineState} (h : AtPush x k bs0 d0 t V j i st) :
    Eventually (x.w.tr bs) (fun s ↦ (i = 64 * x.y.m t ∧ AtFull x k bs0 d0 t V j s) ∨ (i < 64 * x.y.m t ∧ AtEl x k bs0 d0 t V j i s)) st := by
  have L := h.lp
  have i1 := L.i1
  have ile := L.ile
  have hc : (i - 1) / 64 < x.y.m t := L.cle
  have W := winsFr (bs := bs) hx L.mem
  have e14 : (Sym.reg .r14).eval (wenv st.data [(x.B, 216)] [] 0) = x.y.chA t ((i - 1) / 64) ((i - 1) % 64 + 1) := h.r14
  have edx : (Sym.reg .rdx).eval (wenv st.data [(x.B, 216)] [] 0) = x.y.chA t ((i - 1) / 64) 64 := L.rdx
  have e24 : (Sym.load 0 24 8).eval (wenv st.data [(x.B, 216)] [] 0) = x.y.nxt t ((i - 1) / 64 + 1) := L.mem.load (by simp)
  have e9 : (Sym.reg .r9).eval (wenv st.data [(x.B, 216)] [] 0) = x.y.nxt t (x.y.m t) := L.r9
  refine W.walk hp w84 (ret := 0) L.pc (frMatch L.rsp) ⟨trivial, trivial, trivial, trivial⟩ ⟨fun s ⟨h1, c1, h3⟩ ↦ ?_, fun s ⟨h1, c1, h3⟩ ↦ ?_, fun s ⟨h1, c1, h3⟩ ↦ ?_, trivial⟩
  · -- the same chunk
    have hne : (i - 1) % 64 + 1 ≠ 64 := fun e ↦ by
      have := c1.1
      simp only [SBool.eval, e14, edx, e, CmpOp.apply] at this
      simp at this
    refine .done _ (.inr ⟨by omega, ?_, ?_⟩)
    · rw [show i / 64 = (i - 1) / 64 by omega]
      exact L.walk hx W h1 h3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ((h1.regs .r14 (.reg .r14) (by decide +kernel)).trans h.r14).trans ?_
      unfold Lay.chA Lay.elA
      rw [show i / 64 = (i - 1) / 64 by omega, show 64 * x.y.slot t ((i - 1) / 64) + ((i - 1) % 64 + 1) = 64 * x.y.slot t ((i - 1) / 64) + i % 64 by omega]
  · -- the last slot is done
    have ez : (i - 1) % 64 + 1 = 64 := by
      have := c1.2.1
      simp only [SBool.eval, e14, edx, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at this
      exact chA_inj hx ht hc (by omega) (by omega) this
    have ec : (i - 1) / 64 + 1 = x.y.m t := by
      have := c1.1
      simp only [SBool.eval, e24, e9, CmpOp.apply, low_W64, beq_iff_eq] at this
      exact nxt_inj hx ht (Nat.succ_pos _) (by omega) hc (Nat.le_refl _) this
    have ei : i = 64 * x.y.m t := by omega
    refine .done _ (.inl ⟨ei, ?_⟩)
    have L' := L.walk hx W h1 h3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact {
      pc := L'.pc, rsp := L'.rsp, df := L'.df, mem := L'.mem.sub fun _ h ↦ List.mem_cons_of_mem _ h, vk := ei ▸ L'.vk, rbx := ei ▸ L'.rbx, r13 := L'.r13,
      r15 := L'.r15, r12 := L'.r12, cap := ei ▸ L'.cap }
  · -- the next slot
    have ez : (i - 1) % 64 + 1 = 64 := by
      have := c1.2.1
      simp only [SBool.eval, e14, edx, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at this
      exact chA_inj hx ht hc (by omega) (by omega) this
    have ec : (i - 1) / 64 + 1 ≠ x.y.m t := fun e ↦ by
      have := c1.1
      simp only [SBool.eval, e24, e9, e, CmpOp.apply] at this
      simp at this
    have L' := L.walk hx W h1 h3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have ei : i / 64 = (i - 1) / 64 + 1 := by omega
    have r8 : reg s.data .r8 = x.y.nxt t (i / 64) := by rw [ei]; exact (h1.regs .r8 (.load 0 24 8) (by decide +kernel)).trans e24
    have hlt : i < 64 * x.y.m t := by omega
    clear h1 c1 h3 e14 edx e24 e9 W
    rw [← ei] at L'
    exact Eventually.monoR (slot_step hx hp ht L' (by omega) hlt r8) fun _ h ↦ .inr ⟨hlt, h⟩

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFolds
