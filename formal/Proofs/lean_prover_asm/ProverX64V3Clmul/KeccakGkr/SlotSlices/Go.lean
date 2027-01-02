module

public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Fill
public import ProverAsm.Runtime.X64.CallRule
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSlicesClosure0Closure1
public meta import ProverX64V3Clmul.KeccakGkr.SlotSlices.Run
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `slot_slices`' claims: the whole walk

`claim_go`: from its entry the claim calls `__tls_get_addr` for its worker's number, allocates the slot's vector if the slot is not
initialized, and returns with the slot's vector changed by its tasks (`Done`), or the run stops. Its hypothesis on the body of the loop on
the tasks is `TaskOk`.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotSlices

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1

@[expose] public section

/-- A slot that no claim has initialized. -/
abbrev SlotNone (x : Ctx) (d : DataMem) : Prop := WordAt d (x.sl + BitVec.ofNat 64 0) 8 (2 ^ 64 - 1)

/-- **The slot at the claim's entry**: not initialized; or a vector at `p` of the bytes `a`, the claim's to write. -/
def SlotIn [Host] (x : Ctx) : Prop :=
  SlotNone x x.m0.dmem ∨ ∃ p a, SlotAt x x.m0.dmem p a ∧ Blk x p []

/-- **What the claim starts from**, given its blocks `bs` at the return: the slot's vector, or zeros in the new block. -/
def From [Host] (x : Ctx) (bs : List (BitVec 64 × Nat)) (p : BitVec 64) (a : Nat → UInt8) : Prop :=
  SlotAt x x.m0.dmem p a ∧ bs = [] ∨ SlotNone x x.m0.dmem ∧ bs = [(p, x.len)] ∧ a = fun _ ↦ 0

/-- The body before the slot is initialized, at directive `i`, with the slot as at the entry. -/
structure Pre [Host] (x : Ctx) (k i : Nat) (st : MachineState) : Prop extends Body x k i st where
  r14 : reg st.data .r14 = BitVec.ofNat 64 x.start
  own : ∀ q, x.W q → st.data.dmem.get? q = x.m0.dmem.get? q

end

sym_walk w0 := run code [] [] 0 headS
sym_walk w16 := run code jt cutsE 16 slotS
sym_walk w509 := run code jt [517, 518] 509 newS
sym_walk w518 := run code jt cutsE 518 (gotS "malloc@GOTPCREL")
sym_walk w526F := run code jt cutsE 526 frS
sym_walk x605 := run code jt [] 605 frS

public section

variable [Host] {k : Nat} {x : Ctx} {bs : List (BitVec 64 × Nat)}

/-- The claim's bytes after a call. -/
theorem Mem.back (hx : x.Ok) {st st' : MachineState} (h : Mem x st.data.dmem) (hrsp : rspOf st.data = x.B)
    (hc : CallBack x.S x.S' x.R x.W x.m0 bs (fun _ ↦ False) st st') :
    Mem x st'.data.dmem ∧ (∀ q, x.W q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      ∀ i, i < 5384 → st'.data.dmem.get? (x.B + BitVec.ofNat 64 i) = st.data.dmem.get? (x.B + BitVec.ofNat 64 i) := by
  have hf : ∀ q, InRange x.B 5384 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hc.mem q (.inr (.inr (.inl (hx.fr_stk hq)))) (fun hs ↦ (hx.low hrsp hs).2 hq) id
  refine ⟨h.agree (fun q hq ↦ hc.mapped q (.inr (.inr (.inl hq))) (h.stk q hq)) fun q hq ↦ hq.elim (fun hq ↦ ?_) (hf q),
    fun q hq ↦ hc.mem q (.inr (.inl hq)) (fun hs ↦ hx.wstk q hq (hx.low hrsp hs).1) id, fun i hi ↦ hf _ (hx.fr_at hi).2⟩
  exact hc.mem q (hq.elim .inl fun h ↦ .inr (.inr (.inr (.inl h)))) (fun hs ↦ (hx.fix q hq).1 (hx.low hrsp hs).1) id

omit [Host] in
theorem word_back {d d' : DataMem} (h : ∀ i, i < 5384 → d'.get? (x.B + BitVec.ofNat 64 i) = d.get? (x.B + BitVec.ofNat 64 i)) {o v : Nat}
    (ho : o + 8 ≤ 5384) (hw : WordAt d (x.B + BitVec.ofNat 64 o) 8 v) : WordAt d' (x.B + BitVec.ofNat 64 o) 8 v :=
  hw.of_agree fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)

/-- **From the entry to the call of `__tls_get_addr`.** -/
theorem seg0 (hx : x.Ok) (hp : Placed code k) {P : MachineState → Prop}
    (hP : ∀ st1, x.Ran [] x.m0.dmem st1.data.dmem → st1.pc = Kraken.label! "__tls_get_addr@PLT" → retOf st1.data = Host.addrOf (k + 16) →
      rspOf st1.data = x.B → st1.data.df = false → Mem x st1.data.dmem → (∀ q, x.W q → st1.data.dmem.get? q = x.m0.dmem.get? q) →
      reg st1.data .rdi = addrOf workerIdTlsIndexLabel → reg st1.data .rbx = x.data → reg st1.data .r14 = BitVec.ofNat 64 x.start →
      reg st1.data .r15 = x.sv → P st1) : Eventually (x.tr []) P ⟨x.m0, Host.addrOf (k + 0)⟩ := by
  have hfr : Mapped x.m0.dmem x.B 5384 := fun i hi ↦ hx.stk0 (hx.fr_stk (hx.fr_at hi).2)
  have hr : Regs x [] x.m0.dmem [(x.data, 16)] [1] := .of_ro hfr (by simpa using hx.objR (fun _ _ ↦ rfl) (r := (x.data, 16)) (by simp [Ctx.objs])) rfl
  have hwf := hr.wf hx (ret := (Host.addrOf (k + 16)).toBitVec)
  have esp : rspOf x.m0 = x.B + BitVec.ofInt 64 5376 := by
    unfold Ctx.B
    rw [show BitVec.ofInt 64 5376 = BitVec.ofNat 64 5376 by decide, BitVec.sub_add_cancel]
  refine hr.walk hx hp w0 (st := ⟨x.m0, Host.addrOf (k + 0)⟩) rfl (match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨esp, hx.rdi.trans (ptr0 _).symm, trivial⟩
    trivial trivial trivial) ⟨rfl, trivial⟩ ⟨fun st1 ⟨h1, _, h3⟩ ↦ .done _ ?_, trivial⟩
  have r0 : (x.env x.m0 [(x.data, 16)] [1] (Host.addrOf (k + 16)).toBitVec).regions[0]? = some (x.B, 5384) := rfl
  have hoff : ∀ q, ¬ scratchRet x.m0 x.S q → st1.data.dmem.get? q = x.m0.dmem.get? q := fun q hq ↦ hr.same_off hx h1 (by decide +kernel) hq
  have lt : ∀ v : BitVec 64, v.toNat % 256 ^ 8 = v.toNat := fun v ↦ Nat.mod_eq_of_lt (by have := v.isLt; simpa using this)
  refine hP st1 (hr.ran hx h1 (lim := [(0, 0, 5376)]) (by decide +kernel) rfl) h3.1 h3.2 ((h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _))
    (h1.df.trans hx.df.df) ⟨fun i hi ↦ h1.kept_ro hwf _ (hfr i hi), fun q hq ↦ h1.kept_ro hwf _ (hx.stk0 hq), fun q hq ↦ hoff q (hx.fix q hq).1,
      fun q hq ↦ ?_, fun i hi ↦ ?_, ?_⟩ (fun q hq ↦ hoff q (hx.wstk q hq)) (h1.regs .rdi (.label workerIdTlsIndexLabel) (by decide +kernel))
    ((h1.regs .rbx (.ptr 1 0) (by decide +kernel)).trans (ptr0 _)) ((h1.regs .r14 (.reg .rsi) (by decide +kernel)).trans ?_) ?_
  · exact LibcWitness.wordAt_of_write h1 r0 (o := q.1) (n := 8) (by revert q; decide) (v := .reg q.2) (by revert q; decide +kernel) (lt _)
  · refine hr.same hx h1 (lim := [(0, 0, 5376)]) (by decide +kernel) fun p hp b sz hg j _ h2 e ↦ ?_
    cases List.mem_singleton.mp hp
    cases hg
    have e1 := (hx.fr_at (i := 5376 + i) (by omega)).1
    rw [e, (hx.fr_at (i := j) (by have : j < 5376 := h2; omega)).1] at e1
    have : j < 5376 := h2
    omega
  · refine LibcWitness.wordAt_of_write h1 r0 (o := 24) (n := 8) (by decide) (v := .reg .rdx) (by decide +kernel) ?_
    exact (lt _).trans hx.rdx
  · show reg x.m0 .rsi = _
    rw [← hx.rsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact (h1.regs .r15 (.load 1 0 8) (by decide +kernel)).trans (ldW rfl (hx.words (x.data, 0, x.sv.toNat) (by simp [Ctx.ws])))

omit [Host] in
/-- The slot's address, as the code computes it. -/
theorem slot_addr (x : Ctx) : x.arr + (BitVec.ofNat 64 x.w * 1#64) <<< 7 = x.sl := by
  unfold Ctx.sl
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The regions of the walk to the slot. -/
abbrev Ctx.slotRs (x : Ctx) : List (BitVec 64 × Nat) :=
  [(x.sv, 24), (x.tb + addrOf workerIdDtpoffLabel, 8), (x.sl, 24), (x.cl, 24), (x.data, 16)]

theorem slotMatch {m : MachineData} {ret : BitVec 64} (h1 : rspOf m = x.B + 8#64) (h2 : reg m .r15 = x.sv) (h3 : reg m .rbx = x.data)
    (h4 : reg m .rax = x.tb) (h5 : (Sym.load 5 8 8).eval (x.env m x.slotRs [1, 2, 3, 4, 5] ret) = x.cl)
    (h6 : slotTerm.eval (x.env m x.slotRs [1, 2, 3, 4, 5] ret) = x.sl) : Match (x.env m x.slotRs [1, 2, 3, 4, 5] ret) slotS m := by
  have b1 : (x.env m x.slotRs [1, 2, 3, 4, 5] ret).base 1 = x.sv := rfl
  have b2 : (x.env m x.slotRs [1, 2, 3, 4, 5] ret).base 2 = x.tb + addrOf workerIdDtpoffLabel := rfl
  have b3 : (x.env m x.slotRs [1, 2, 3, 4, 5] ret).base 3 = x.sl := rfl
  have b4 : (x.env m x.slotRs [1, 2, 3, 4, 5] ret).base 4 = x.cl := rfl
  have b5 : (x.env m x.slotRs [1, 2, 3, 4, 5] ret).base 5 = x.data := rfl
  have k1 : m.regs.get64 .r15 = (Sym.ptr 1 0).eval (x.env m x.slotRs [1, 2, 3, 4, 5] ret) := by simp only [Sym.eval, b1, ptr0]; exact h2
  have k2 : m.regs.get64 .rbx = (Sym.ptr 5 0).eval (x.env m x.slotRs [1, 2, 3, 4, 5] ret) := by simp only [Sym.eval, b5, ptr0]; exact h3
  have a1 : (Sym.bin .add .W64 (.reg .rax) (.label workerIdDtpoffLabel)).eval (x.env m x.slotRs [1, 2, 3, 4, 5] ret) =
      (x.env m x.slotRs [1, 2, 3, 4, 5] ret).base 2 + BitVec.ofInt 64 0 := by
    rw [b2, ptr0]
    show reg m .rax + addrOf workerIdDtpoffLabel = _
    rw [h4]
  have a2 := h5.trans (b4.symm.trans (ptr0 _).symm)
  have a3 := h6.trans (b3.symm.trans (ptr0 _).symm)
  exact match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨frame_known h1, k1, k2, trivial⟩ trivial trivial ⟨a1, a2, a3, trivial⟩

/-- **From the return of `__tls_get_addr` to the slot**: initialized (35), or not (509). -/
theorem seg16 (hx : x.Ok) (hp : Placed code k) (hstop : x.stop < 2 ^ 64) {st : MachineState} (h : Pre x k 16 st) (hrax : reg st.data .rax = x.tb)
    (hrbx : reg st.data .rbx = x.data) (hr15 : reg st.data .r15 = x.sv) :
    Seg x bs (fun st1 ↦ ∃ i, Pre x k i st1 ∧ reg st1.data .r12 = x.sl ∧ WordAt st1.data.dmem (x.B + BitVec.ofNat 64 40) 8 x.c2.toNat ∧
      (i = 509 ∧ reg st1.data .rcx = x.cl ∧ SlotNone x x.m0.dmem ∨ i = 35 ∧ ¬ SlotNone x x.m0.dmem)) st := by
  have hf := h.mem.fix
  have hsl : Mapped st.data.dmem x.sl 24 := fun i hi ↦ by rw [h.own _ (hx.slot.2.2 i hi)]; exact hx.slot.1 i hi
  have m : ∀ {r : BitVec 64 × Nat}, r ∈ x.objs → RegOk x bs st.data.dmem r := fun hr ↦ hx.objR hf hr
  have hr : Regs x bs st.data.dmem x.slotRs [1, 2, 3, 4, 5] :=
    .of_ro h.mem.fr (by simpa using ⟨m (by simp [Ctx.objs]), hx.numR hf, hx.slotR hsl, m (by simp [Ctx.objs]), m (by simp [Ctx.objs])⟩) rfl
  have W : ∀ (a : BitVec 64) (o v n : Nat), (a, o, v) ∈ x.ws → (a, n) ∈ x.objs → o + 8 ≤ n → WordAt st.data.dmem (a + BitVec.ofNat 64 o) 8 v :=
    fun a o v n h1 h2 h3 ↦ hx.envW hf h1 (a, n) h2 rfl h3
  generalize hE : x.env st.data x.slotRs [1, 2, 3, 4, 5] 0 = E
  have L10 : (Sym.load 1 0 8).eval E = x.arr := by subst hE; exact ldW rfl (W x.sv 0 _ 24 (by simp [Ctx.ws]) (by simp [Ctx.objs]) (by decide))
  have L18 : (Sym.load 1 8 8).eval E = 1#64 := by subst hE; exact ld rfl (W x.sv 8 _ 24 (by simp [Ctx.ws]) (by simp [Ctx.objs]) (by decide))
  have L20 : (Sym.load 2 0 8).eval E = BitVec.ofNat 64 x.w := by
    subst hE; exact ld rfl (at0 (hx.num.1.of_agree fun i hi ↦ hf _ (.inl (hx.num.2.2 i hi))))
  have L58 : (Sym.load 5 8 8).eval E = x.cl := by subst hE; exact ldW rfl (W x.data 8 _ 16 (by simp [Ctx.ws]) (by simp [Ctx.objs]) (by decide))
  have L416 : (Sym.load 4 16 8).eval E = x.c2 := by subst hE; exact ldW rfl (W x.cl 16 _ 24 (by simp [Ctx.ws]) (by simp [Ctx.objs]) (by decide))
  have Lsl : slotTerm.eval E = x.sl := by
    have l1 : E.load 1 0 8 = x.arr := L10
    have l2 : E.load 2 0 8 = BitVec.ofNat 64 x.w := L20
    have l3 : E.load 1 8 8 = 1#64 := L18
    simp only [slotTerm, Sym.eval, BinOp.apply, low_W64, ext_W64, l1, l2, l3]
    exact slot_addr x
  have hm : Match E slotS st.data := by
    subst hE
    exact slotMatch h.rsp hr15 hrbx hrax L58 Lsl
  have none_iff : ∀ b, (SBool.cmp .eq .W64 (.load 3 0 8) (.lit 18446744073709551615)).eval E = b → (b = true ↔ SlotNone x x.m0.dmem) := fun b hb ↦ by
    have hw : WordAt x.m0.dmem (x.sl + BitVec.ofNat 64 0) 8 ((Sym.load 3 0 8).eval E).toNat := by
      have h0 : WordAt st.data.dmem x.sl 8 (word st.data.dmem x.sl).toNat := LibcWitness.wordAt_of_byteOf fun i hi ↦ by
        rw [List.getElem_map, List.getElem_range]
        exact Sym.get?_of_word (fun j hj ↦ hsl j (by omega)) (by simpa using hi)
      have e : (Sym.load 3 0 8).eval E = word st.data.dmem x.sl := by subst hE; exact ldW rfl (at0 h0)
      rw [e]
      refine at0 (h0.of_agree fun i hi ↦ (h.own _ ?_).symm)
      exact hx.slot.2.2 i (by omega)
    rw [← hb]
    constructor
    · intro h1
      have : (Sym.load 3 0 8).eval E = 18446744073709551615#64 := by simpa [SBool.eval, Sym.eval, CmpOp.apply] using h1
      rw [this] at hw; exact hw
    · intro h1
      have : (Sym.load 3 0 8).eval E = 18446744073709551615#64 := BitVec.eq_of_toNat_eq (LibcWitness.WordAt.eq hw h1)
      simp only [SBool.eval, this, CmpOp.apply]
      show (low .W64 18446744073709551615#64 == low .W64 (BitVec.ofNat 64 18446744073709551615)) = true
      decide
  have back : ∀ {i : Nat} {S : SState} {st1 : MachineState}, Match E S st1.data → writesWithin S [(0, 40, 48)] = true →
      S.reg .rsp = some (.ptr 0 8) → S.reg .r14 = some (.reg .r14) → st1.pc = Host.addrOf (k + i) → Pre x k i st1 := by
    subst hE
    exact fun h1 hl a1 a2 h3 ↦ ⟨⟨h3, h1.regs _ _ a1, h1.df.trans h.df, hr.keep hx h.mem h1 hl rfl rfl⟩, (h1.regs _ _ a2).trans h.r14,
      fun q hq ↦ (hr.same hx h1 hl fun p hp b sz hg j _ h2 e ↦ by
        cases List.mem_singleton.mp hp
        cases hg
        exact hx.wstk q hq (e ▸ hx.fr_stk (hx.fr_at (by have : j < 48 := h2; omega)).2)).trans (h.own q hq)⟩
  have c2 : ∀ {S : SState} {st1 : MachineState}, Match E S st1.data → (∀ i < 8, findWrite 0 (40 + i) S.mem = some (.load 4 16 8, i)) →
      WordAt st1.data.dmem (x.B + BitVec.ofNat 64 40) 8 x.c2.toNat := fun {S st1} h1 hs ↦ by
    have r0 : E.regions[0]? = some (x.B, 5384) := by subst hE; rfl
    refine LibcWitness.wordAt_of_write h1 r0 (o := 40) (n := 8) (by decide) hs ?_
    rw [L416]; exact Nat.mod_eq_of_lt (by have := x.c2.isLt; simpa using this)
  have ran : ∀ {S : SState} {m' : MachineData}, Match E S m' → writesWithin S [(0, 40, 48)] = true → x.Ran bs st.data.dmem m'.dmem := by
    subst hE; exact fun h1 hl ↦ hr.ran hx h1 hl rfl
  refine hr.walk hx hp w16 (ret := 0) h.pc (hE ▸ hm) ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  rw [hE]
  refine ⟨fun st1 ⟨_, c1, _⟩ ↦ ?_, fun st1 ⟨h1, c1, h3⟩ ↦ .done _ (.inr ⟨ran h1 (by decide +kernel), 509, back h1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) h3, (h1.regs .r12 slotTerm (by decide +kernel)).trans Lsl, c2 h1 (by decide +kernel),
      .inl ⟨rfl, (h1.regs .rcx (.load 5 8 8) (by decide +kernel)).trans L58, (none_iff _ c1.1).1 rfl⟩⟩),
    fun st1 ⟨h1, c1, h3⟩ ↦ ?_, fun st1 ⟨h1, c1, h3⟩ ↦ .done _ (.inr ⟨ran h1 (by decide +kernel), 35, back h1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) h3, (h1.regs .r12 slotTerm (by decide +kernel)).trans Lsl, c2 h1 (by decide +kernel), .inr ⟨rfl, fun hn ↦ ?_⟩⟩), trivial⟩
  · -- the worker has a slot
    exfalso
    have hz := test_zero c1.1
    have l1 : E.load 1 16 8 = BitVec.ofNat 64 x.T := by subst hE; exact ld rfl (W x.sv 16 _ 24 (by simp [Ctx.ws]) (by simp [Ctx.objs]) (by decide))
    have l2 : E.load 2 0 8 = BitVec.ofNat 64 x.w := L20
    have l3 : E.load 1 8 8 = 1#64 := L18
    have hT : x.T < 2 ^ 64 := LibcWitness.WordAt.lt64 (hx.words (x.sv, 16, x.T) (by simp [Ctx.ws]))
    have hw := hx.worker
    have key : BitVec.ofNat 64 x.T - BitVec.ofNat 64 x.w * 1#64 ≠ 0#64 := fun e ↦ by
      have := ofNat_inj hT (by omega) (show BitVec.ofNat 64 x.T = BitVec.ofNat 64 x.w by rw [BitVec.mul_one] at e; bv_omega)
      omega
    simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, l1, l2, l3] at hz
    split at hz
    · exact absurd hz (by decide)
    · exact key hz
  · exfalso
    have e2 : (Sym.load 0 24 8).eval E = BitVec.ofNat 64 x.stop := by subst hE; exact ld rfl h.mem.stop
    have e1 : (Sym.reg .r14).eval E = BitVec.ofNat 64 x.start := by subst hE; exact h.r14
    have : BitVec.ult (BitVec.ofNat 64 x.start) (BitVec.ofNat 64 x.stop) = false := by
      have := c1.1
      simp only [SBool.eval, e1, e2, CmpOp.apply, low_W64, Bool.not_eq_true'] at this
      exact this
    have hlt := hx.lt
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstop, Nat.mod_eq_of_lt (by omega)] at this
    exact this hlt
  · exact absurd ((none_iff _ c1.2.1).2 hn) (by decide)

/-- The size of the new vector, as the code computes it. -/
@[expose] def sizeTerm : Sym :=
  .bin .add .W64 (.bin .shl .W64 (.reg .r13) (.lit 10)) (.bin .mul .W64 (.bin .shl .W64 (.reg .r13) (.lit 10)) (.lit 2))

/-- The regions of the walk to the count of slots. -/
abbrev Ctx.newRs (x : Ctx) : List (BitVec 64 × Nat) := [(x.cl, 24), (x.p1, 8), (x.p2, 8), (x.p3, 8)]

/-- **`malloc` failed**: the claim's stop, which names the call. -/
theorem fail526 (href : Host.refuses) (hx : x.Ok) (hp : Placed code k) {st : MachineState} (h : Body x k 526 st) (hrax : reg st.data .rax = 0) : Eventually (x.tr bs) (ClaimNull (sliceCalls k)) st := by
  have hr := h.frame (bs := bs)
  have ne : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval (x.env st.data [] [] 0) = false → False := fun hc ↦ by
    have e : (x.env st.data [] [] 0).regs .rax = 0#64 := hrax
    simp [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply] at hc
    exact hc e
  refine (ClaimNull.of_run (s := .c "malloc" (Host.addrOf (k + 526)) VecExit) (by simp [sliceCalls]) h.pc hrax href
    (hr.walkR (fun _ _ h ↦ .single h) hx hp w526F (ret := 0) h.pc h.frMatch ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st1 ⟨h1, _, h3⟩ ↦ ?_, fun st1 ⟨_, c1, _⟩ ↦ (ne c1.2.1).elim,
    fun st1 ⟨_, c1, _⟩ ↦ (ne c1.2.1).elim, trivial⟩)).of_imp fun _ _ h ↦ .inl (step1Acc_iff.mp h)
  have hr1 : Regs x bs st1.data.dmem [] [] := ⟨fun i hi ↦ h1.kept_ro (hr.wf hx) _ (h.mem.fr i hi), fun _ h ↦ absurd h List.not_mem_nil, List.not_mem_nil,
    fun i r h ↦ by simp at h⟩
  refine hr1.walkR (fun _ _ h ↦ .single h) hx hp x605 (ret := (Host.addrOf (k + 609)).toBitVec) h3
    (match_ofMachine_ro (ro := []) ⟨rfl, trivial⟩ ⟨frame_known (h1.regs .rsp (.ptr 0 8) (by decide +kernel)), trivial⟩ trivial trivial trivial) ⟨rfl, trivial⟩
    ⟨fun st2 ⟨h2, _, h4⟩ ↦ .done _ ⟨h4.1, ?_⟩, trivial⟩
  rw [show reg st2.data .rdi = _ from h2.regs .rdi (.lit 8) (by decide +kernel)]
  exact ⟨(by decide : 8#64 ≠ 0#64), href⟩

/-- **To the count of the slots**, past the check of the vector's size. -/
theorem seg509 (hx : x.Ok) (hp : Placed code k) {st : MachineState} (h : Pre x k 509 st) (hrcx : reg st.data .rcx = x.cl)
    (hr12 : reg st.data .r12 = x.sl) (hc2 : WordAt st.data.dmem (x.B + BitVec.ofNat 64 40) 8 x.c2.toNat) :
    Seg x bs (fun st1 ↦ Pre x k 518 st1 ∧ reg st1.data .r12 = x.sl ∧ reg st1.data .r13 = BitVec.ofNat 64 x.slots ∧
      WordAt st1.data.dmem (x.B + BitVec.ofNat 64 40) 8 x.c2.toNat) st := by
  have hf := h.mem.fix
  have m : ∀ {r : BitVec 64 × Nat}, r ∈ x.objs → RegOk x bs st.data.dmem r := fun hr ↦ hx.objR hf hr
  have hr : Regs x bs st.data.dmem x.newRs [1, 2, 3, 4] :=
    .of_ro h.mem.fr (by simpa using ⟨m (by simp [Ctx.objs]), m (by simp [Ctx.objs]), m (by simp [Ctx.objs]), m (by simp [Ctx.objs])⟩) rfl
  have W : ∀ (a : BitVec 64) (o v n : Nat), (a, o, v) ∈ x.ws → (a, n) ∈ x.objs → o + 8 ≤ n → WordAt st.data.dmem (a + BitVec.ofNat 64 o) 8 v :=
    fun a o v n h1 h2 h3 ↦ hx.envW hf h1 (a, n) h2 rfl h3
  have L1 : (Sym.load 1 8 8).eval (x.env st.data x.newRs [1, 2, 3, 4] 0) = x.p1 := ldW rfl (W x.cl 8 _ 24 (by simp [Ctx.ws]) (by simp [Ctx.objs]) (by decide))
  have L2 : (Sym.load 2 0 8).eval (x.env st.data x.newRs [1, 2, 3, 4] 0) = x.p2 := ldW rfl (W x.p1 0 _ 8 (by simp [Ctx.ws]) (by simp [Ctx.objs]) (by decide))
  have L3 : (Sym.load 3 0 8).eval (x.env st.data x.newRs [1, 2, 3, 4] 0) = x.p3 := ldW rfl (W x.p2 0 _ 8 (by simp [Ctx.ws]) (by simp [Ctx.objs]) (by decide))
  have L4 : (Sym.load 4 0 8).eval (x.env st.data x.newRs [1, 2, 3, 4] 0) = BitVec.ofNat 64 x.slots :=
    ld rfl (W x.p3 0 _ 8 (by simp [Ctx.ws]) (by simp [Ctx.objs]) (by decide))
  have b1 : (x.env st.data x.newRs [1, 2, 3, 4] 0).base 1 = x.cl := rfl
  have b2 : (x.env st.data x.newRs [1, 2, 3, 4] 0).base 2 = x.p1 := rfl
  have b3 : (x.env st.data x.newRs [1, 2, 3, 4] 0).base 3 = x.p2 := rfl
  have b4 : (x.env st.data x.newRs [1, 2, 3, 4] 0).base 4 = x.p3 := rfl
  have hm : Match (x.env st.data x.newRs [1, 2, 3, 4] 0) newS st.data := by
    have k1 : st.data.regs.get64 .rcx = (Sym.ptr 1 0).eval (x.env st.data x.newRs [1, 2, 3, 4] 0) := by simp only [Sym.eval, b1, ptr0]; exact hrcx
    have a1 := L1.trans (b2.symm.trans (ptr0 _).symm)
    have a2 := L2.trans (b3.symm.trans (ptr0 _).symm)
    have a3 := L3.trans (b4.symm.trans (ptr0 _).symm)
    exact match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨frame_known h.rsp, k1, trivial⟩ trivial trivial ⟨a1, a2, a3, trivial⟩
  have small : (SBool.cmp .ult .W64 (.load 4 0 8) (.lit 3002399751580331)).eval (x.env st.data x.newRs [1, 2, 3, 4] 0) = true :=
    (ult_lit (a := .load 4 0 8) hx.slots_lt (by decide) L4).trans (decide_eq_true hx.small)
  have fin : ∀ {st1 : MachineState} {S : SState}, Match (x.env st.data x.newRs [1, 2, 3, 4] 0) S st1.data → writesWithin S [] = true →
      S.reg .rsp = some (.ptr 0 8) → S.reg .r12 = some (.reg .r12) → S.reg .r14 = some (.reg .r14) → S.reg .r13 = some (.load 4 0 8) →
      st1.pc = Host.addrOf (k + 518) → x.Ran bs st.data.dmem st1.data.dmem ∧ Pre x k 518 st1 ∧ reg st1.data .r12 = x.sl ∧
        reg st1.data .r13 = BitVec.ofNat 64 x.slots ∧ WordAt st1.data.dmem (x.B + BitVec.ofNat 64 40) 8 x.c2.toNat :=
    fun h1 hl a1 a2 a3 a4 h3 ↦ ⟨hr.ran hx h1 hl rfl,
      ⟨⟨h3, h1.regs _ _ a1, h1.df.trans h.df, hr.keep hx h.mem h1 hl rfl rfl⟩, (h1.regs _ _ a3).trans h.r14,
        fun q hq ↦ (hr.same hx h1 hl fun _ h ↦ absurd h List.not_mem_nil).trans (h.own q hq)⟩, (h1.regs _ _ a2).trans hr12, (h1.regs _ _ a4).trans L4,
      hr.word hx h1 hl (by decide) rfl hc2⟩
  refine hr.walk hx hp w509 (ret := 0) h.pc hm ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨h1, c1, h3⟩ ↦ ?_, fun st1 ⟨h1, c1, h3⟩ ↦ ?_, trivial⟩ <;> first
    | exact .done _ (.inr (fin h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h3))
    | exact absurd (small.symm.trans c1.1) Bool.noConfusion

/-- **To the call of `malloc`**, with the vector's size. -/
theorem seg518 (hx : x.Ok) (hp : Placed code k) {st : MachineState} (h : Pre x k 518 st)
    (hr12 : reg st.data .r12 = x.sl) (hr13 : reg st.data .r13 = BitVec.ofNat 64 x.slots)
    (hc2 : WordAt st.data.dmem (x.B + BitVec.ofNat 64 40) 8 x.c2.toNat) {P : MachineState → Prop}
    (hP : ∀ st1, x.Ran bs st.data.dmem st1.data.dmem → st1.pc = Kraken.label! "malloc" → retOf st1.data = Host.addrOf (k + 526) →
      rspOf st1.data = x.B → st1.data.df = false → Mem x st1.data.dmem → (∀ q, x.W q → st1.data.dmem.get? q = x.m0.dmem.get? q) →
      reg st1.data .rdi = BitVec.ofNat 64 x.len → reg st1.data .r12 = x.sl → reg st1.data .r13 = BitVec.ofNat 64 x.slots →
      reg st1.data .r14 = BitVec.ofNat 64 x.start → reg st1.data .r15 = BitVec.ofNat 64 x.len →
      WordAt st1.data.dmem (x.B + BitVec.ofNat 64 40) 8 x.c2.toNat → P st1) : Eventually (x.tr bs) P st := by
  obtain ⟨g1, g2⟩ := hx.gotR h.mem.fix (bs := bs) (l := "malloc") (by decide) (by decide)
  have hl : gotLabel "malloc" = "malloc@GOTPCREL" := by decide
  have hr : Regs x bs st.data.dmem [(gotAddr "malloc", 8)] [1] := .of_ro h.mem.fr (by simpa using g1) rfl
  have hm : Match (x.env st.data [(gotAddr "malloc", 8)] [1] (Host.addrOf (k + 526)).toBitVec) (gotS "malloc@GOTPCREL") st.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨frame_known h.rsp, trivial⟩ ⟨by rw [← hl]; rfl, trivial⟩ trivial trivial
  have L5 : (Sym.load 1 0 8).eval (x.env st.data [(gotAddr "malloc", 8)] [1] (Host.addrOf (k + 526)).toBitVec) = (Kraken.label! "malloc").toBitVec :=
    ldW rfl (at0 g2)
  have Lr : sizeTerm.eval (x.env st.data [(gotAddr "malloc", 8)] [1] (Host.addrOf (k + 526)).toBitVec) = BitVec.ofNat 64 x.len := by
    have l : (x.env st.data [(gotAddr "malloc", 8)] [1] (Host.addrOf (k + 526)).toBitVec).regs .r13 = BitVec.ofNat 64 x.slots := hr13
    simp only [sizeTerm, Sym.eval, BinOp.apply, low_W64, ext_W64, l]
    exact len_eq x.slots
  have hpos := hx.pos
  have hsm := hx.small
  have hle : x.len = 3072 * x.slots := rfl
  have nz : sizeTerm.eval (x.env st.data [(gotAddr "malloc", 8)] [1] (Host.addrOf (k + 526)).toBitVec) = 0 → False := fun h0 ↦ by
    have := congrArg BitVec.toNat (Lr.symm.trans h0)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact absurd this (by show x.len ≠ 0; omega)
  refine hr.walk hx hp w518 h.pc hm ⟨trivial, trivial, rfl, trivial⟩ ⟨fun st1 ⟨_, c1, _⟩ ↦ (nz (test_zero c1.2.1)).elim,
    fun st1 ⟨_, c1, _⟩ ↦ (nz (test_zero c1.2.1)).elim, fun st1 ⟨h1, _, h3⟩ ↦ .done _ ?_, trivial⟩
  refine hP st1 (hr.ran hx h1 (lim := [(0, 0, 8)]) (by decide +kernel) rfl) (h3.1.trans ?_) h3.2
    ((h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _)) (h1.df.trans h.df) (hr.keep hx h.mem h1 (lim := [(0, 0, 8)]) (by decide +kernel) rfl rfl)
    (fun q hq ↦ (hr.same_off hx h1 (by decide +kernel) (hx.wstk q hq)).trans (h.own q hq)) ((h1.regs .rdi sizeTerm (by decide +kernel)).trans Lr)
    ((h1.regs .r12 (.reg .r12) (by decide +kernel)).trans hr12) ((h1.regs .r13 (.reg .r13) (by decide +kernel)).trans hr13)
    ((h1.regs .r14 (.reg .r14) (by decide +kernel)).trans h.r14) ((h1.regs .r15 sizeTerm (by decide +kernel)).trans Lr)
    (hr.word hx h1 (lim := [(0, 0, 8)]) (by decide +kernel) (by decide) rfl hc2)
  rw [L5]; exact Int64.ofBitVec_toBitVec _

/-- **The claim's walk**: at most two segment ends, then the return with `Done`. -/
theorem claim_go (hx : x.Ok) (hp : Placed code k) (hst : ∀ s, ClaimNull (sliceCalls k) s → x.stp s) {δ : Nat → Nat → UInt8} (task : TaskOk x k δ) (hstop : x.stop < 2 ^ 64) (hslot : SlotIn x)
    {Mid : List (BitVec 64 × Nat) → DataMem → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop}
    (hMid : ∀ bs d, (∀ q, InRange x.sl 24 q → d.get? q = x.m0.dmem.get? q) → Mid bs d)
    (hEnd : ∀ bs p a st, From x bs p a → Done x p (runs δ (x.stop - x.start) x.start a) st → End bs st) :
    AllocGo x.rt x.S x.tb x.R x.W x.m0 Mid x.stp End 2 [] ⟨x.m0, Host.addrOf (k + 0)⟩ := by
  have hslot' : ∀ d : DataMem, (∀ q, x.W q → d.get? q = x.m0.dmem.get? q) → ∀ q, InRange x.sl 24 q → d.get? q = x.m0.dmem.get? q :=
    fun d hd q hq ↦ hd q (hx.slot_off hq).1
  rw [AllocGo]
  refine seg0 hx hp fun st1 hran hpc hret hrsp hdf hmem hown hrdi hrbx hr14 hr15 ↦ .inr ⟨hran, ?_⟩
  refine .tls (hx.heapCall hrsp (by call_rule hdf) hmem.stk) hpc (by rw [hrdi]; exact hx.idx.2.1) (by rw [hrdi]; exact hx.idx.1) fun st2 hc hrax ↦ ?_
  obtain ⟨m2, w2, -⟩ := hmem.back hx hrsp hc
  have own2 : ∀ q, x.W q → st2.data.dmem.get? q = x.m0.dmem.get? q := fun q hq ↦ (w2 q hq).trans (hown q hq)
  refine ⟨hMid _ _ (hslot' _ own2), ?_⟩
  have ax : reg st2.data .rax = x.tb := by
    have hi : WordAt st1.data.dmem (addrOf workerIdTlsIndexLabel + 8#64) 8 0 := hx.idx.2.2.of_agree fun i hi ↦ hmem.fix _ (.inl (hx.idx.2.1 _ (by
      rw [show addrOf workerIdTlsIndexLabel + 8#64 + BitVec.ofNat 64 i = addrOf workerIdTlsIndexLabel + BitVec.ofNat 64 (8 + i) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact inRange_ofNat (by omega) (by decide))))
    rw [hrax, hrdi, hi.2]; exact BitVec.add_zero _
  have P2 : Pre x k 16 st2 := ⟨⟨hc.pc.trans hret, by rw [hc.rsp, hrsp], hc.df, m2⟩, (hc.regs .r14 rfl).trans hr14, own2⟩
  refine AllocGo.run (Eventually.monoR (seg16 hx hp hstop P2 ax ((hc.regs .rbx rfl).trans hrbx) ((hc.regs .r15 rfl).trans hr15)) fun st3 h ↦
    h.imp_right (And.imp_right ?_))
  rintro ⟨i, P3, r12, c2, ⟨rfl, rcx, hn⟩ | ⟨rfl, hn⟩⟩
  · refine AllocGo.run (Eventually.monoR (seg509 hx hp P3 rcx r12 c2) fun st3' h ↦ h.imp_right (And.imp_right ?_))
    rintro ⟨P3', r12a, r13a, c2a⟩
    have hsm := hx.small
    rw [AllocGo]
    refine seg518 hx hp P3' r12a r13a c2a fun st4 hran4 hpc4 hret4 hrsp4 hdf4 hmem4 hown4 rdi4 r12' r13' r14' r15' c2' ↦ .inr ⟨hran4, ?_⟩
    have hpos := hx.pos
    have hle : x.len = 3072 * x.slots := rfl
    have elen : (reg st4.data .rdi).toNat = x.len := by rw [rdi4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine .malloc (hx.heapCall hrsp4 (by call_rule hdf4) hmem4.stk) hpc4 (by rw [elen]; omega) fun st5 bs' hc5 hres ↦ ?_
    obtain ⟨m5, w5, f5⟩ := hmem4.back hx hrsp4 hc5
    have own5 : ∀ q, x.W q → st5.data.dmem.get? q = x.m0.dmem.get? q := fun q hq ↦ (w5 q hq).trans (hown4 q hq)
    refine ⟨hMid _ _ (hslot' _ own5), ?_⟩
    have B5 : Body x k 526 st5 := ⟨hc5.pc.trans hret4, by rw [hc5.rsp, hrsp4], hc5.df, m5⟩
    rw [AllocGo]
    rcases hres with ⟨h0, rfl, hr⟩ | ⟨nb, -, rfl⟩
    · exact Eventually.monoR (fail526 hr hx hp B5 h0) fun _ h ↦ .inl (hst _ h)
    · rw [elen] at nb ⊢
      have hb : Blk x (reg st5.data .rax) [(reg st5.data .rax, x.len)] := ⟨nb.noWrap, fun i hi ↦ by
        have hin := inRange_ofNat (a := reg st5.data .rax) hi (by omega)
        have hw : InWords [(reg st5.data .rax, x.len)] (reg st5.data .rax + BitVec.ofNat 64 i) := ⟨_, List.mem_singleton.2 rfl, hin⟩
        have ho := nb.off _ hin
        exact ⟨.inr (.inr (.inr (.inr hw))), .inr (.inr hw), fun h ↦ ho (h.elim .inl fun h ↦ .inr (.inr (.inr (.inl h)))),
          fun h ↦ ho (.inr (.inr (.inl h))), fun h ↦ ho (.inr (.inl (hx.slot_off h).1))⟩⟩
      refine Eventually.monoR (fill526 hx hp task hstop hb hsm B5 nb.ne rfl ((hc5.regs .r12 rfl).trans r12') ((hc5.regs .r13 rfl).trans r13')
        ((hc5.regs .r14 rfl).trans r14') ((hc5.regs .r15 rfl).trans r15') (word_back f5 (by decide) c2')
        (fun i hi ↦ by rw [own5 _ (hx.slot.2.2 i hi)]; exact hx.slot.1 i hi) nb.mapped) fun st6 h ↦ h.imp_right (And.imp_right fun h ↦ ?_)
      exact hEnd _ _ _ _ (.inr ⟨hn, rfl, rfl⟩) h
  · rcases hslot with hs | ⟨p, a, hs, hb⟩
    · exact absurd hs hn
    have hlen : x.len < 2 ^ 64 := by
      rcases Nat.lt_or_ge x.len (2 ^ 64) with h | h
      · exact h
      · have h1 := (hb.off (x.B - p).toNat (by have := (x.B - p).isLt; omega)).2.2.2.1
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, show p + (x.B - p) = x.B by rw [BitVec.add_comm, BitVec.sub_add_cancel]] at h1
        exact absurd (hx.fr_stk (hx.fr_iff.2 (by omega))) h1
    have wblk : ∀ i < x.len, x.W (p + BitVec.ofNat 64 i) := fun i hi ↦ by
      rcases (hb.off i hi).2.1 with h | h | ⟨_, h, -⟩
      · exact h
      · exact absurd h (hb.off i hi).2.2.2.1
      · cases h
    refine AllocGo.pad (k := 0) 1 st3 fun d' hd ↦ ?_
    have hstk : ∀ q, scratchRet x.m0 x.S q → (d'.get? q).isSome := fun q hq ↦ by rw [hd q (.inr (.inr (.inl hq)))]; exact P3.mem.stk q hq
    have own' : ∀ q, x.W q → d'.get? q = x.m0.dmem.get? q := fun q hq ↦ (hd q (.inr (.inl hq))).trans (P3.own q hq)
    refine ⟨hMid _ _ (hslot' _ own'), ?_⟩
    rw [AllocGo]
    have A : At35 x k p a ⟨{ st3.data with dmem := d' }, st3.pc⟩ := ⟨⟨P3.pc, P3.rsp, P3.df, P3.mem.agree hstk fun q hq ↦ hd q (hq.elim
      (fun hq ↦ hq.elim .inl fun h ↦ .inr (.inr (.inr (.inl h)))) fun hq ↦ .inr (.inr (.inl (hx.fr_stk hq))))⟩, r12, P3.r14,
      word_back (fun i hi ↦ hd _ (.inr (.inr (.inl (hx.fr_stk (hx.fr_at hi).2))))) (by decide) c2,
      hs.agree (hslot' _ own') fun i hi ↦ own' _ (wblk i hi)⟩
    exact Eventually.monoR (from35 hx hp task hstop hb A) fun st6 h ↦ h.imp_right (And.imp_right fun h ↦ hEnd _ _ _ _ (.inl ⟨hs, rfl⟩) h)

end

end ProverX64V3Clmul.KeccakGkr.SlotSlices
