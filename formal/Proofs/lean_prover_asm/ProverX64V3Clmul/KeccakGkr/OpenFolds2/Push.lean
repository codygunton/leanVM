module

public import ProverX64V3Clmul.KeccakGkr.OpenFolds.Row
public import ProverX64V3Clmul.KeccakGkr.OpenFolds2.Walks
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure02
public meta import ProverX64V3Clmul.KeccakGkr.OpenFolds2.Walks
import ProverAsm.Heavy

/-!
# `step_sums::<2>`'s folds: the loop on a row's elements

The vector has space for `64` elements and doubles (`realloc`) when it is full.

- `foldCalls`: the calls whose failures a claim names.
- `Lp`: the loop's registers with `i` elements in the vector and `c` slots taken; `AtPush` (its head), `AtEl` (an element to load), `AtTmp` (the
  element in the frame), `AtFull` (the row is complete).
- `push_step`, `el_step`, `store_step`: the passes; `grow`: the call of `realloc`; `push_go`: the loop, to the complete row.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFolds2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure02
open ProverX64V3Clmul.BitFold (inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (WinOk Wins RegOk wenv ldW ld at0 ptr0 add_off apart_of_off ofNat_inj rest_ok)
open ProverX64V3Clmul.KeccakGkr.OpenFolds

@[expose] public section

/-- **The calls whose failures are the claim's only stops**: the row's vector, its growth, and the two blocks of `BitFold::new`, placed at `kn`. -/
def foldCalls [Host] (k kn : Nat) : List LibSite :=
  .c "malloc" (Host.addrOf (k + 53)) VecExit :: .c "realloc" (Host.addrOf (k + 146)) VecExit :: BitFold.nullCalls kn

/-- The words that a task adds to the frame. -/
def taskL (x : Ctx 2) (t : Nat) : List (Nat × BitVec 64) := [(88, x.y.buf), (56, BitVec.ofNat 64 t), (24, x.y.sa t)]

/-- The loop at directive `p`, with `i` elements in the vector of `64 2^j`, `c` slots taken. -/
structure Lp [Host] (x : Ctx 2) (k p : Nat) (bs0 : List (BitVec 64 × Nat)) (d0 : DataMem) (t : Nat) (V : BitVec 64) (j i c : Nat) (st : MachineState) : Prop
    extends At x k p (taskL x t) st where
  vk : Vk x bs0 d0 t V (64 * 2 ^ j) i st.data.dmem
  r10 : reg st.data .r10 = BitVec.ofNat 64 i
  rax : reg st.data .rax = V
  r13 : reg st.data .r13 = V
  rbx : reg st.data .rbx = BitVec.ofNat 64 (24 * (i - 1))
  r12 : reg st.data .r12 = BitVec.ofNat 64 (64 * 2 ^ j)
  r11 : reg st.data .r11 = x.y.nxt t (x.y.m t)
  r8 : reg st.data .r8 = x.y.nxt t c
  r9 : reg st.data .r9 = x.y.sa t
  rdx : reg st.data .rdx = x.y.chA t (c - 1) 64
  i1 : 1 ≤ i
  ile : i ≤ 64 * x.y.m t
  cap : i ≤ 64 * 2 ^ j
  jle : j ≤ Nat.clog 2 (x.y.m t)
  c1 : 1 ≤ c
  cle : c ≤ x.y.m t

/-- The head of the loop. -/
structure AtPush [Host] (x : Ctx 2) (k : Nat) (bs0 : List (BitVec 64 × Nat)) (d0 : DataMem) (t : Nat) (V : BitVec 64) (j i : Nat) (st : MachineState) : Prop where
  lp : Lp x k 89 bs0 d0 t V j i ((i - 1) / 64 + 1) st
  r15 : reg st.data .r15 = x.y.chA t ((i - 1) / 64) ((i - 1) % 64 + 1)

/-- Element `i` is next. -/
structure AtEl [Host] (x : Ctx 2) (k : Nat) (bs0 : List (BitVec 64 × Nat)) (d0 : DataMem) (t : Nat) (V : BitVec 64) (j i : Nat) (st : MachineState) : Prop where
  lp : Lp x k 108 bs0 d0 t V j i (i / 64 + 1) st
  r15 : reg st.data .r15 = x.y.elA t i

/-- Element `i` is in the frame. -/
structure AtTmp [Host] (x : Ctx 2) (k p : Nat) (bs0 : List (BitVec 64 × Nat)) (d0 : DataMem) (t : Nat) (V : BitVec 64) (j i : Nat) (st : MachineState) : Prop where
  lp : Lp x k p bs0 d0 t V j i (i / 64 + 1) st
  r15 : reg st.data .r15 = x.y.elA t i + BitVec.ofNat 64 24
  tmp : ∀ o < 24, st.data.dmem.get? (x.B + BitVec.ofNat 64 (104 + o)) = some (eB (x.y.el t i) o)

/-- The row is complete. -/
structure AtFull [Host] (x : Ctx 2) (k : Nat) (bs0 : List (BitVec 64 × Nat)) (d0 : DataMem) (t : Nat) (V : BitVec 64) (j : Nat) (st : MachineState) : Prop
    extends At x k 174 (taskL x t) st where
  vk : Vk x bs0 d0 t V (64 * 2 ^ j) (64 * x.y.m t) st.data.dmem
  r10 : reg st.data .r10 = BitVec.ofNat 64 (64 * x.y.m t)
  r13 : reg st.data .r13 = V
  r12 : reg st.data .r12 = BitVec.ofNat 64 (64 * 2 ^ j)
  cap : 64 * x.y.m t ≤ 64 * 2 ^ j

end

sym_walk w89 := run code jt [94, 108, 174] 89 frS
sym_walk w94 := run code jt [108, 200, 204] 94 s94

public section

section
variable [Host] {k : Nat} {x : Ctx 2} {bs bs0 : List (BitVec 64 × Nat)} {d0 : DataMem} {t : Nat} {V : BitVec 64} {j i c : Nat}

/-- The loop after a walk that writes only the frame, below its words, and keeps the loop's registers. -/
theorem Lp.walk (hx : x.Ok) {p p' : Nat} {st st' : MachineState} (h : Lp x k p bs0 d0 t V j i c st) {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64}
    (hw : Wins x.w bs st.data.dmem ((x.B, 216) :: rs) ro) {S : SState} (hm : Match (wenv st.data ((x.B, 216) :: rs) ro ret) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + p')) (hl : writesWithin S [(0, 104, 128)] = true)
    (hr : ([.r10, .rax, .r13, .rbx, .r12, .r11, .r8, .r9, .rdx] : List Reg64).all (fun r ↦ S.reg r == some (.reg r)) = true) (hsp : S.reg .rsp = some (.ptr 0 8)) :
    Lp x k p' bs0 d0 t V j i c st' := by
  have hr : ∀ r ∈ ([.r10, .rax, .r13, .rbx, .r12, .r11, .r8, .r9, .rdx] : List Reg64), reg st'.data r = reg st.data r := fun r hr' ↦
    hm.regs r _ (beq_iff_eq.1 (List.all_eq_true.1 hr r hr'))
  refine {
    pc := hpc, rsp := hm.regs .rsp _ hsp, df := hm.df.trans h.df, mem := ?_, vk := ?_, r10 := (hr _ (by simp)).trans h.r10, rax := (hr _ (by simp)).trans h.rax,
    r13 := (hr _ (by simp)).trans h.r13, rbx := (hr _ (by simp)).trans h.rbx, r12 := (hr _ (by simp)).trans h.r12, r11 := (hr _ (by simp)).trans h.r11,
    r8 := (hr _ (by simp)).trans h.r8, r9 := (hr _ (by simp)).trans h.r9, rdx := (hr _ (by simp)).trans h.rdx, i1 := h.i1, ile := h.ile, cap := h.cap, jle := h.jle, c1 := h.c1, cle := h.cle }
  · exact h.mem.walk hx hw hm hl (fun _ h ↦ h) rfl fun p hp h0 ↦ absurd (by cases List.mem_singleton.1 hp; rfl) h0
  · refine h.vk.frame h.cap fun q hq ↦ Wins.byte hw hm hl fun p hp b n hg i _ h2 e ↦ ?_
    cases List.mem_singleton.1 hp
    cases hg
    exact hq (e ▸ hx.fr_stk (by have : i < 128 := h2; omega))

/-- **The next slot's chunk.** -/
theorem slot_step (hx : x.Ok) (hp : Placed code k) (ht : t < x.y.gs.length) {st : MachineState} (h : Lp x k 94 bs0 d0 t V j i (i / 64) st) (hz : i % 64 = 0)
    (hlt : i < 64 * x.y.m t) : Eventually (x.w.tr bs) (AtEl x k bs0 d0 t V j i) st := by
  have hc : i / 64 < x.y.m t := by omega
  obtain ⟨s1, s2⟩ := hx.lay.slots t ht
  obtain ⟨s3, s4⟩ := s2 (i / 64) hc
  have hfit := hx.lay.fit t ht (i / 64) hc
  have hwt := (hx.lay.wt _ (hx.lay.win t ht)).1
  have hm' : (x.y.sl t).length = x.y.m t := rfl
  have R1 : RegOk x.w bs st.data.dmem (x.y.nxt t (i / 64), 8) := hx.fixR h.mem (by decide) s3.1 (by
    unfold NoWrap at s1 ⊢
    unfold Lay.nxt
    rw [Sym.toNat_add_ofNat _ _ (by omega)]
    omega) fun u hu ↦ .inl (s4 u hu)
  obtain ⟨R2, a2, a4⟩ := hx.saR (bs := bs) h.mem ht
  have W : Wins x.w bs st.data.dmem [(x.B, 216), (x.y.nxt t (i / 64), 8), (x.y.sa t, 16)] [1, 2] := winsRo hx h.mem (by simpa using ⟨R1, R2⟩) rfl
  generalize hE : wenv st.data [(x.B, 216), (x.y.nxt t (i / 64), 8), (x.y.sa t, 16)] [1, 2] 0 = E
  have l1 : (Sym.load 1 0 8).eval E = BitVec.ofNat 64 (x.y.slot t (i / 64)) := by
    subst hE; exact ld rfl (at0 (s3.of_agree fun u hu ↦ h.mem.fix _ (.inl (s4 u hu))))
  have l2 : (Sym.load 2 0 8).eval E = x.y.wp (x.y.win t) := by subst hE; exact ldW rfl a2
  have l4 : (Sym.load 2 8 8).eval E = BitVec.ofNat 64 (x.y.wt (x.y.win t)).size := by
    subst hE; exact ld rfl a4
  obtain ⟨ck1, ck2⟩ := chunk_ok l4 l1 hfit (wt_lt hx ht)
  have hm : Match E s94 st.data := by
    subst hE
    exact match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨frame_known h.rsp, h.r8.trans (ptr0 _).symm, h.r9.trans (ptr0 _).symm, trivial⟩ trivial trivial trivial
  refine W.walk hp w94 (ret := 0) h.pc (hE ▸ hm) ⟨trivial, trivial, trivial, trivial⟩ ?_
  rw [hE]
  refine ⟨fun s ⟨_, c1, _⟩ ↦ absurd (ck1.symm.trans c1.1) Bool.false_ne_true, fun s ⟨_, c1, _⟩ ↦ absurd (ck2.symm.trans c1.1) Bool.false_ne_true,
    fun s ⟨h1, _, h3⟩ ↦ .done _ ?_, trivial⟩
  have ech : ∀ z, x.y.wp (x.y.win t) + (BitVec.ofNat 64 (x.y.slot t (i / 64)) <<< 6 + BitVec.ofNat 64 (x.y.slot t (i / 64)) <<< 6 * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 +
      BitVec.ofNat 64 (24 * z) = x.y.chA t (i / 64) z := fun z ↦ by
    rw [shl6, tri8, add_off]; unfold Lay.chA; congr 2; omega
  have ev : (add64 (.load 2 0 8) (mulL (tri (.bin .shl .W64 (.load 1 0 8) (.lit 6))) 8)).eval E = x.y.chA t (i / 64) 0 := by
    have l1' : E.load 1 0 8 = BitVec.ofNat 64 (x.y.slot t (i / 64)) := l1
    have l2' : E.load 2 0 8 = x.y.wp (x.y.win t) := l2
    simp only [add64, mulL, tri, Sym.eval, BinOp.apply, low_W64, ext_W64, l1', l2', NativeRustcX64.Sym.shiftCount_lit .W64 6 (by decide)]
    have := ech 0
    rwa [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have edx : reg s.data .rdx = x.y.chA t (i / 64) 64 := by
    refine (h1.regs .rdx (.bin .add .W64 (.lit 1536) (add64 (.load 2 0 8) (mulL (tri (.bin .shl .W64 (.load 1 0 8) (.lit 6))) 8))) (by decide +kernel)).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at ev ⊢
    rw [ev, BitVec.add_comm]
    unfold Lay.chA
    rw [add_off]
    exact congrArg (x.y.wp (x.y.win t) + BitVec.ofNat 64 ·) (by omega)
  have e15 : reg s.data .r15 = x.y.elA t i := by
    refine ((h1.regs .r15 (add64 (.load 2 0 8) (mulL (tri (.bin .shl .W64 (.load 1 0 8) (.lit 6))) 8)) (by decide +kernel)).trans ev).trans ?_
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
      r10 := (h1.regs .r10 (.reg .r10) (by decide +kernel)).trans h.r10, rax := (h1.regs .rax (.reg .rax) (by decide +kernel)).trans h.rax,
      r13 := (h1.regs .r13 (.reg .r13) (by decide +kernel)).trans h.r13, rbx := (h1.regs .rbx (.reg .rbx) (by decide +kernel)).trans h.rbx,
      r12 := (h1.regs .r12 (.reg .r12) (by decide +kernel)).trans h.r12, r11 := (h1.regs .r11 (.reg .r11) (by decide +kernel)).trans h.r11,
      r8 := (h1.regs .r8 (.ptr 1 8) (by decide +kernel)).trans ew, r9 := (h1.regs .r9 (.ptr 2 0) (by decide +kernel)).trans (ptr0 _), rdx := edx, i1 := h.i1, ile := h.ile, cap := h.cap, jle := h.jle,
      c1 := Nat.succ_pos _, cle := hc }, e15⟩
  · exact h.mem.walk hx W h1 (lim := []) (by decide +kernel) (fun _ h ↦ h) rfl fun _ h ↦ absurd h List.not_mem_nil
  · exact h.vk.frame h.cap fun q hq ↦ Wins.off hx W h1 (by decide +kernel) hq

/-- **The head of the loop**: the row is complete, or the next element is in the current chunk or in the next slot's. -/
theorem push_step (hx : x.Ok) (hp : Placed code k) (ht : t < x.y.gs.length) {st : MachineState} (h : AtPush x k bs0 d0 t V j i st) :
    Eventually (x.w.tr bs) (fun s ↦ (i = 64 * x.y.m t ∧ AtFull x k bs0 d0 t V j s) ∨ (i < 64 * x.y.m t ∧ AtEl x k bs0 d0 t V j i s)) st := by
  have L := h.lp
  have i1 := L.i1
  have ile := L.ile
  have hc : (i - 1) / 64 < x.y.m t := L.cle
  have W := winsFr (bs := bs) hx L.mem
  have e15 : (Sym.reg .r15).eval (wenv st.data [(x.B, 216)] [] 0) = x.y.chA t ((i - 1) / 64) ((i - 1) % 64 + 1) := h.r15
  have edx : (Sym.reg .rdx).eval (wenv st.data [(x.B, 216)] [] 0) = x.y.chA t ((i - 1) / 64) 64 := L.rdx
  have e8 : (Sym.reg .r8).eval (wenv st.data [(x.B, 216)] [] 0) = x.y.nxt t ((i - 1) / 64 + 1) := L.r8
  have e11 : (Sym.reg .r11).eval (wenv st.data [(x.B, 216)] [] 0) = x.y.nxt t (x.y.m t) := L.r11
  refine W.walk hp w89 (ret := 0) L.pc (frMatch L.rsp) ⟨trivial, trivial, trivial, trivial⟩ ⟨fun s ⟨h1, c1, h3⟩ ↦ ?_, fun s ⟨h1, c1, h3⟩ ↦ ?_, fun s ⟨h1, c1, h3⟩ ↦ ?_, trivial⟩
  · -- the same chunk
    have hne : (i - 1) % 64 + 1 ≠ 64 := fun e ↦ by
      have := c1.1
      simp only [SBool.eval, e15, edx, e, CmpOp.apply] at this
      simp at this
    refine .done _ (.inr ⟨by omega, ?_, ?_⟩)
    · rw [show i / 64 = (i - 1) / 64 by omega]
      exact L.walk hx W h1 h3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ((h1.regs .r15 (.reg .r15) (by decide +kernel)).trans h.r15).trans ?_
      unfold Lay.chA Lay.elA
      rw [show i / 64 = (i - 1) / 64 by omega, show 64 * x.y.slot t ((i - 1) / 64) + ((i - 1) % 64 + 1) = 64 * x.y.slot t ((i - 1) / 64) + i % 64 by omega]
  · -- the last slot is done
    have ez : (i - 1) % 64 + 1 = 64 := by
      have := c1.2.1
      simp only [SBool.eval, e15, edx, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at this
      exact chA_inj hx ht hc (by omega) (by omega) this
    have ec : (i - 1) / 64 + 1 = x.y.m t := by
      have := c1.1
      simp only [SBool.eval, e8, e11, CmpOp.apply, low_W64, beq_iff_eq] at this
      exact nxt_inj hx ht (Nat.succ_pos _) (by omega) hc (Nat.le_refl _) this
    have ei : i = 64 * x.y.m t := by omega
    refine .done _ (.inl ⟨ei, ?_⟩)
    have L' := L.walk hx W h1 h3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact {
      pc := L'.pc, rsp := L'.rsp, df := L'.df, mem := L'.mem, vk := ei ▸ L'.vk, r10 := ei ▸ L'.r10, r13 := L'.r13,
      r12 := L'.r12, cap := ei ▸ L'.cap }
  · -- the next slot
    have ez : (i - 1) % 64 + 1 = 64 := by
      have := c1.2.1
      simp only [SBool.eval, e15, edx, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at this
      exact chA_inj hx ht hc (by omega) (by omega) this
    have ec : (i - 1) / 64 + 1 ≠ x.y.m t := fun e ↦ by
      have := c1.1
      simp only [SBool.eval, e8, e11, e, CmpOp.apply] at this
      simp at this
    have L' := L.walk hx W h1 h3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have ei : i / 64 = (i - 1) / 64 + 1 := by omega
    have hlt : i < 64 * x.y.m t := by omega
    clear h1 c1 h3 e15 edx e8 e11 W
    rw [← ei] at L'
    exact Eventually.monoR (slot_step hx hp ht L' (by omega) hlt) fun _ h ↦ .inr ⟨hlt, h⟩

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFolds2
