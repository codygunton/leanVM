module

public import ProverX64V3Clmul.KeccakGkr.OpenFolds.Push
public import ProverAsm.Commit.X64.LeafHash.Digest
public import ProverAsm.Runtime.X64.CallRule
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure0
public meta import ProverX64V3Clmul.KeccakGkr.OpenFolds.Walks
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `step_sums`' folds: the row's loop

- `el_step`: element `i` to the frame; `store_step`: from the frame to the vector.
- `grow`: a full vector gets twice its space by `realloc`, which ends a segment.
- `push_go`: the loop from its head to the complete row, with one segment end for each doubling from `64` elements.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFolds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure0
open ProverX64V3Clmul.BitFold (inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (WinOk Wins RegOk wenv ldW ld at0 ptr0 add_off apart_of_off ofNat_inj)

@[expose] public section

/-- The space that the code asks for: the larger of twice the vector's and what the rest of the chunk needs. -/
def maxT : Sym := .ite (.and (.not (.cmp .ult .W64 (add64 (.reg .r15) (.lit 64)) (add64 (.reg .r15) (.reg .r15))))
  (.not (.cmp .eq .W64 (add64 (.reg .r15) (.lit 64)) (add64 (.reg .r15) (.reg .r15))))) (add64 (.reg .r15) (.lit 64)) (add64 (.reg .r15) (.reg .r15))

/-- Its bytes. -/
def sizeT : Sym := add64 (mulL maxT 8) (mulL (mulL maxT 8) 2)

end

sym_walk w106 := run code jt [77, 114] 106 s106
sym_walk w77 := run code jt [84] 77 s77
sym_walk w114 := run code jt [186] 114 s114
sym_walk w141 := run code jt [77] 141 frS

public section

/-- **Bytes that a walk moves**: byte `a + o` of region `r` is written from byte `a' + o` of region `r'` as the walk found it. -/
theorem moved [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r r' a a' n sz : Nat} {b b' : BitVec 64} (hr : env.regions[r]? = some (b, sz))
    (ha : a + n ≤ sz) (hb : env.base r' = b') (hf : ∀ o < n, findWrite r (a + o) S.mem = some (.load r' (a' + 8 * (o / 8)) 8, o % 8)) {f : Nat → UInt8}
    (h : ∀ o < n, env.mem0.get? (b' + BitVec.ofNat 64 (a' + o)) = some (f o)) : ∀ o < n, m.dmem.get? (b + BitVec.ofNat 64 (a + o)) = some (f o) := fun o ho ↦ by
  rw [hm.mem r b sz hr (a + o) (by omega), memByte, hf o ho]
  show some (Sym.byteOf (env.load r' (a' + 8 * (o / 8)) 8) (o % 8)) = _
  rw [byteOf_load (Nat.mod_lt _ (by decide)) (by decide), hb, show a' + 8 * (o / 8) + o % 8 = a' + o by omega, h o ho]
  rfl

section
variable [Kraken.Labels] {x : Ctx} {bs bs0 : List (BitVec 64 × Nat)} {d0 : DataMem} {t : Nat} {V : BitVec 64} {cap i : Nat}

omit [Kraken.Labels] in
theorem back24 (y V : BitVec 64) : y + V = V + (y + 24#64) + BitVec.ofInt 64 (-24) := by
  rw [show BitVec.ofInt 64 (-24) = -24#64 by decide]
  bv_omega

/-- The frame's place for an element has an address that is a multiple of 16. -/
theorem align104 (hx : x.Ok) {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} :
    ((alignFactAt 0 104 16).1.eval (wenv m ((x.B, 216) :: rs) ro ret)).toNat < (alignFactAt 0 104 16).2 := by
  have h1 := hx.fr_at (i := 104) (by decide)
  obtain ⟨e, h2, h3, h4⟩ := hx.B_toNat
  have h5 := hx.align
  have e1 : (alignFactAt 0 104 16).1.eval (wenv m ((x.B, 216) :: rs) ro ret) = (x.B + BitVec.ofNat 64 104) &&& 15#64 := by
    show ((Sym.bin .and .W64 (.ptr 0 104) (.lit (16 - 1))).eval _) = _
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  rw [e1, BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, h1]
  show _ < 1
  omega

theorem Ctx.Fix.rd {q : BitVec 64} (h : x.Fix q) : AllocRd x.S x.R x.W x.m0 bs q := h.elim .inl fun h ↦ .inr (.inr (.inr (.inl h)))

/-- A frame byte after a call of the allocator. -/
theorem frame_back (hx : x.Ok) {st st' : MachineState} (hrsp : rspOf st.data = x.B) (hc : CallBack x.S x.S' x.R x.W x.m0 bs (fun _ ↦ False) st st') {u : Nat} (hu : u < 216) :
    st'.data.dmem.get? (x.B + BitVec.ofNat 64 u) = st.data.dmem.get? (x.B + BitVec.ofNat 64 u) := by
  obtain ⟨-, -, -, h3⟩ := hx.B_toNat
  exact hc.mem _ (.inr (.inr (.inl (hx.fr_stk hu)))) (fun hs ↦ (hx.low hrsp (by omega) (LibcWitness.scratch_scratchRet hs)).2 hs u hu rfl) id

/-- The vector's space is a word. -/
theorem Vk.cap_lt {d : DataMem} (h : Vk x bs0 d0 t V cap i d) : 24 * cap < 2 ^ 64 := by
  have := h.nw
  unfold NoWrap at this
  omega

/-- The bytes of a part of the vector's block, for a claim that holds it. -/
theorem Vk.reg {d : DataMem} (h : Vk x bs0 d0 t V cap i d) (hb : (V, 24 * cap) ∈ bs) {o n : Nat} (hn : 0 < n) (ho : o + n ≤ 24 * cap) :
    RegOk x.w bs d (V + BitVec.ofNat 64 o, n) := by
  have h1 := h.nw
  unfold NoWrap at h1
  refine ⟨hn, fun u hu ↦ ?_, ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [add_off]; exact h.map _ (by have : u < n := hu; omega)
  · unfold NoWrap
    show (V + BitVec.ofNat 64 o).toNat + n ≤ _
    rw [Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [add_off]; exact .inr (.inr (.inr (.inr ⟨_, hb, inRange_of_lt _ (by have : u < n := hu; show o + u < 24 * cap; omega)⟩)))
  · rw [add_off]; exact h.stk (by have : u < n := hu; omega)

end

section
variable [Host] {k kn : Nat} {x : Ctx} {bs bs0 : List (BitVec 64 × Nat)} {d0 : DataMem} {t : Nat} {V : BitVec 64} {j i : Nat}

/-- **Element `i` to the frame**; then the vector has space for it, or is full. -/
theorem el_step (hx : x.Ok) (hp : Placed code k) (ht : t < x.y.gs.length) (hi : i < 64 * x.y.m t) {st : MachineState} (h : AtEl x k bs0 d0 t V j i st) :
    Eventually (x.w.tr bs) (fun s ↦ (i < 64 * 2 ^ j ∧ AtTmp x k 77 bs0 d0 t V j i s) ∨ (i = 64 * 2 ^ j ∧ AtTmp x k 114 bs0 d0 t V j i s)) st := by
  have L := h.lp
  have hcap := L.cap
  have hlt := L.vk.cap_lt
  obtain ⟨R, Rb⟩ := elR (bs := bs) hx L.mem ht hi
  have W : Wins x.w bs st.data.dmem [(x.B, 216), (x.y.elA t i, 24)] [1] := winsRo hx L.mem (by simpa using R) rfl
  have hm : Match (wenv st.data [(x.B, 216), (x.y.elA t i, 24)] [1] 0) s106 st.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨frame_known L.rsp, h.r14.trans (ptr0 _).symm, trivial⟩ trivial ⟨align104 hx, trivial⟩ trivial
  have ebx : (Sym.reg .rbx).eval (wenv st.data [(x.B, 216), (x.y.elA t i, 24)] [1] 0) = BitVec.ofNat 64 i := L.rbx
  have e15 : (Sym.reg .r15).eval (wenv st.data [(x.B, 216), (x.y.elA t i, 24)] [1] 0) = BitVec.ofNat 64 (64 * 2 ^ j) := L.r15
  have mk : ∀ {S : SState} {s : MachineState} {p : Nat}, Match (wenv st.data [(x.B, 216), (x.y.elA t i, 24)] [1] 0) S s.data → s.pc = Host.addrOf (k + p) →
      writesWithin S [(0, 104, 128)] = true → ([.rbx, .rax, .r13, .r11, .r15, .r9, .r12, .rdx] : List Reg64).all (fun r ↦ S.reg r == some (.reg r)) = true →
      S.reg .rsp = some (.ptr 0 8) → S.reg .r14 = some (.ptr 1 24) →
      (∀ o < 24, findWrite 0 (104 + o) S.mem = some (.load 1 (0 + 8 * (o / 8)) 8, o % 8)) → AtTmp x k p bs0 d0 t V j i s := fun h1 h3 a1 a2 a3 a4 a5 ↦
    ⟨L.walk hx W h1 h3 a1 a2 a3, h1.regs .r14 _ a4, moved (r := 0) (r' := 1) (b := x.B) (b' := x.y.elA t i) (sz := 216) h1 rfl (by decide) rfl a5 fun o ho ↦ by
      rw [Nat.zero_add]; exact Rb o ho⟩
  refine W.walk hp w106 (ret := 0) L.pc hm ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨h1, c1, h3⟩ ↦ .done _ (.inl ⟨?_, ?_⟩), fun s ⟨h1, c1, h3⟩ ↦ .done _ (.inr ⟨?_, ?_⟩), trivial⟩
  · refine Nat.lt_of_le_of_ne hcap fun e ↦ ?_
    have := c1.1
    simp only [SBool.eval, ebx, e15, ← e, CmpOp.apply] at this
    simp at this
  · exact mk h1 h3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have := c1.1
    simp only [SBool.eval, ebx, e15, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at this
    exact ofNat_inj (by omega) (by omega) this
  · exact mk h1 h3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The element to the vector.** -/
theorem store_step (hx : x.Ok) (hp : Placed code k) (hi : i < 64 * x.y.m t) (hb : (V, 24 * (64 * 2 ^ j)) ∈ bs) (hlt : i < 64 * 2 ^ j) {st : MachineState}
    (h : AtTmp x k 77 bs0 d0 t V j i st) : Eventually (x.w.tr bs) (AtPush x k bs0 d0 t V j (i + 1)) st := by
  have L := h.lp
  have i1 := L.i1
  have hw := L.vk.nw
  unfold NoWrap at hw
  have R := L.vk.reg hb (o := 24 * i) (n := 24) (by decide) (by omega)
  have W : Wins x.w bs st.data.dmem [(x.B, 216), (V + BitVec.ofNat 64 (24 * i), 24)] [] := by
    refine wins hx L.mem (by simpa using R) fun u r hu ↦ .inr ?_
    cases u with
    | zero =>
      cases hu
      refine ⟨fun o ho ↦ ?_, fun v r' hv hr' ↦ ?_⟩
      · rw [add_off]; exact .inr (.inr ⟨_, hb, inRange_of_lt _ (by have : o < 24 := ho; show 24 * i + o < 24 * (64 * 2 ^ j); omega)⟩)
      · cases v with
        | zero => exact absurd rfl hv
        | succ v => cases hr'
    | succ u => cases hu
  have hm : Match (wenv st.data [(x.B, 216), (V + BitVec.ofNat 64 (24 * i), 24)] [] 0) s77 st.data := by
    have a1 : (add64 (.reg .r11) (.reg .rax)).eval (wenv st.data [(x.B, 216), (V + BitVec.ofNat 64 (24 * i), 24)] [] 0) =
        V + BitVec.ofNat 64 (24 * i) + BitVec.ofInt 64 (-24) := by
      have e1 : (wenv st.data [(x.B, 216), (V + BitVec.ofNat 64 (24 * i), 24)] [] 0).regs .r11 = BitVec.ofNat 64 (24 * (i - 1)) := L.r11
      have e2 : (wenv st.data [(x.B, 216), (V + BitVec.ofNat 64 (24 * i), 24)] [] 0).regs .rax = V := L.rax
      simp only [add64, Sym.eval, BinOp.apply, low_W64, ext_W64, e1, e2]
      rw [show 24 * i = 24 * (i - 1) + 24 by omega, BitVec.ofNat_add]
      generalize BitVec.ofNat 64 (24 * (i - 1)) = y
      exact back24 _ _
    exact match_ofMachine_ro (ro := []) ⟨rfl, rfl, trivial⟩ ⟨frame_known L.rsp, trivial⟩ trivial ⟨align104 hx, trivial⟩ ⟨a1, trivial⟩
  refine W.walk hp w77 (ret := 0) L.pc hm ⟨trivial, trivial⟩ ⟨fun s ⟨h1, _, h3⟩ ↦ .done _ ?_, trivial⟩
  have hl : writesWithin w77.S0 [(1, 0, 24)] = true := by decide +kernel
  have same : ∀ q, (∀ o < 24, q ≠ V + BitVec.ofNat 64 (24 * i + o)) → s.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    Wins.byte W h1 hl fun p hp b n hg o _ h2 e ↦ by
      cases List.mem_singleton.1 hp
      cases hg
      exact hq o h2 (by rw [e, add_off])
  have offb : ∀ q, AllocRd x.S x.R x.W x.m0 bs0 q → ∀ o < 24, q ≠ V + BitVec.ofNat 64 (24 * i + o) := fun q hq o ho e ↦ L.vk.off _ (by omega) (e ▸ hq)
  have mv := moved (r := 1) (r' := 0) (a := 0) (a' := 104) (n := 24) (sz := 24) (b := V + BitVec.ofNat 64 (24 * i)) (b' := x.B) h1 rfl (by decide) rfl
    (by decide +kernel) (f := eB (x.y.el t i)) h.tmp
  have r14 : reg s.data .r14 = x.y.chA t (i / 64) (i % 64 + 1) := by
    refine ((h1.regs .r14 (.reg .r14) (by decide +kernel)).trans h.r14).trans ?_
    unfold Lay.elA Lay.chA
    rw [add_off]
    congr 2
  refine ⟨{
      pc := h3, rsp := h1.regs .rsp (.ptr 0 8) (by decide +kernel), df := h1.df.trans L.df, mem := ?_, vk := ?_,
      rbx := ?_, rax := (h1.regs .rax (.reg .rax) (by decide +kernel)).trans L.rax,
      r13 := (h1.regs .r13 (.reg .r13) (by decide +kernel)).trans L.r13, r11 := ?_,
      r15 := (h1.regs .r15 (.reg .r15) (by decide +kernel)).trans L.r15, r9 := (h1.regs .r9 (.reg .r9) (by decide +kernel)).trans L.r9,
      r12 := (h1.regs .r12 (.reg .r12) (by decide +kernel)).trans L.r12, rdx := (h1.regs .rdx (.reg .rdx) (by decide +kernel)).trans L.rdx,
      i1 := Nat.succ_pos _, ile := hi, cap := hlt, jle := L.jle, c1 := L.c1, cle := L.cle }, r14⟩
  · refine L.mem.walk hx W h1 hl (fun _ h ↦ h) rfl fun p hp _ b n hg o ho ↦ ?_
    cases List.mem_singleton.1 hp
    cases hg
    rw [add_off]
    have ho : o < 24 := ho
    exact ⟨fun hf ↦ L.vk.off _ (by omega) hf.rd, L.vk.stk (by omega)⟩
  · refine ⟨L.vk.nw, L.vk.off, fun u hu ↦ h1.kept_ro W.wf _ (L.vk.map u hu), fun u hu ↦ ?_, fun q hq hn hm ↦ (same q (offb q hq)).trans (L.vk.kp q hq hn hm)⟩
    by_cases hu' : u < 24 * i
    · refine (same _ fun o ho e ↦ ?_).trans (L.vk.bytes u hu')
      have := ofNat_inj (by omega) (by omega) (BitVec.add_right_inj _ |>.1 e)
      omega
    · have := mv (u - 24 * i) (by omega)
      rw [add_off, show 24 * i + (0 + (u - 24 * i)) = u by omega] at this
      rw [this]
      unfold Lay.rb
      rw [show u / 24 = i by omega, show u % 24 = u - 24 * i by omega]
  · refine (h1.regs .rbx (.bin .add .W64 (.reg .rbx) (.lit 1)) (by decide +kernel)).trans ?_
    have e : (wenv st.data [(x.B, 216), (V + BitVec.ofNat 64 (24 * i), 24)] [] 0).regs .rbx = BitVec.ofNat 64 i := L.rbx
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, e]
    rw [← BitVec.ofNat_add]
  · refine (h1.regs .r11 (.bin .add .W64 (.lit 24) (.reg .r11)) (by decide +kernel)).trans ?_
    have e : (wenv st.data [(x.B, 216), (V + BitVec.ofNat 64 (24 * i), 24)] [] 0).regs .r11 = BitVec.ofNat 64 (24 * (i - 1)) := L.r11
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, e]
    rw [← BitVec.ofNat_add]
    congr 1
    omega

/-! ## The growth -/

omit [Host] in
/-- A vector of 64 elements or more asks for twice its space. -/
theorem maxT_eval [Kraken.Labels] {env : Env} {n : Nat} (h64 : 64 ≤ n) (hn : 2 * n < 2 ^ 64) (h : env.regs .r15 = BitVec.ofNat 64 n) : maxT.eval env = BitVec.ofNat 64 (2 * n) := by
  have ea : (add64 (.reg .r15) (.lit 64)).eval env = BitVec.ofNat 64 (n + 64) := by
    simp only [add64, Sym.eval, BinOp.apply, low_W64, ext_W64, h]; rw [← BitVec.ofNat_add]
  have eb : (add64 (.reg .r15) (.reg .r15)).eval env = BitVec.ofNat 64 (2 * n) := by
    simp only [add64, Sym.eval, BinOp.apply, low_W64, ext_W64, h]; rw [← BitVec.ofNat_add, Nat.two_mul]
  have hc : (SBool.and (.not (.cmp .ult .W64 (add64 (.reg .r15) (.lit 64)) (add64 (.reg .r15) (.reg .r15))))
      (.not (.cmp .eq .W64 (add64 (.reg .r15) (.lit 64)) (add64 (.reg .r15) (.reg .r15))))).eval env = false := by
    simp only [SBool.eval, ea, eb, CmpOp.apply, low_W64]
    by_cases e : n = 64
    · subst e; decide
    · have : BitVec.ult (BitVec.ofNat 64 (n + 64)) (BitVec.ofNat 64 (2 * n)) = true := by
        rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn]; omega
      rw [this]; rfl
  unfold maxT
  rw [Sym.eval, hc]
  exact eb

omit [Host] in
theorem sizeT_eval [Kraken.Labels] {env : Env} {n : Nat} (h : maxT.eval env = BitVec.ofNat 64 n) : sizeT.eval env = BitVec.ofNat 64 (24 * n) := by
  simp only [sizeT, add64, mulL, Sym.eval, BinOp.apply, low_W64, ext_W64, h]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  omega

/-- After `realloc`'s return, the element still in the frame. -/
structure AtBack (x : Ctx) (k : Nat) (t j i : Nat) (V : BitVec 64) (st : MachineState) : Prop
    extends At x k 141 ((64, x.y.chA t (i / 64) 64) :: (72, BitVec.ofNat 64 (24 * (i - 1))) :: (24, x.y.nxt t (i / 64 + 1)) :: taskL x t) st where
  rbx : reg st.data .rbx = BitVec.ofNat 64 i
  rax : reg st.data .rax = V
  r15 : reg st.data .r15 = BitVec.ofNat 64 (64 * 2 ^ (j + 1))
  rbp : reg st.data .rbp = x.y.nxt t (x.y.m t)
  r14 : reg st.data .r14 = x.y.elA t i + BitVec.ofNat 64 24
  tmp : ∀ o < 24, st.data.dmem.get? (x.B + BitVec.ofNat 64 (104 + o)) = some (eB (x.y.el t i) o)

/-- **`realloc` failed**: the claim's stop, which names the call. -/
theorem back_null (hx : x.Ok) (hp : Placed code k) {st : MachineState} (h : AtBack x k t j i 0 st) : Eventually (x.w.tr bs) (ClaimNull (foldCalls k kn)) st := by
  have W := winsFr (bs := bs) hx h.mem
  have ea : (wenv st.data [(x.B, 216)] [] (Host.addrOf (k + 194)).toBitVec).regs .rax = 0#64 := h.rax
  refine (ClaimNull.of_run (s := .c "realloc" (Host.addrOf (k + 141)) VecExit) (by simp [foldCalls]) h.pc h.rax
    (W.walkR (fun _ _ h ↦ h) hp w141 (ret := (Host.addrOf (k + 194)).toBitVec) h.pc (frMatch h.rsp) ⟨trivial, rfl, trivial⟩
      ⟨fun s ⟨_, c1, _⟩ ↦ ?_, fun s ⟨h1, _, h3⟩ ↦ ?_, trivial⟩)).of_imp fun _ _ h ↦ .inl (step1Acc_iff.mp h)
  · exfalso
    have := c1.1
    simp [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply] at this
    exact this ea
  · refine .done _ ⟨h3.1, ?_⟩
    rw [show reg s.data .rdi = _ from h1.regs .rdi (.lit 8) (by decide +kernel)]
    exact (by decide : 8#64 ≠ 0#64)

/-- **From `realloc`'s return** to the store, with the new block. -/
theorem back_step (hx : x.Ok) (hp : Placed code k) {st : MachineState} (h : AtBack x k t j i V st) (hi1 : 1 ≤ i) (hi : i < 64 * x.y.m t) (hcap : i ≤ 64 * 2 ^ (j + 1))
    (hj : j + 1 ≤ Nat.clog 2 (x.y.m t)) (hne : V ≠ 0) (hv : Vk x bs0 d0 t V (64 * 2 ^ (j + 1)) i st.data.dmem) :
    Eventually (x.w.tr bs) (AtTmp x k 77 bs0 d0 t V (j + 1) i) st := by
  have W := winsFr (bs := bs) hx h.mem
  have ea : (Sym.reg .rax).eval (wenv st.data [(x.B, 216)] [] (Host.addrOf (k + 194)).toBitVec) = V := h.rax
  refine W.walk hp w141 (ret := (Host.addrOf (k + 194)).toBitVec) h.pc (frMatch h.rsp) ⟨trivial, rfl, trivial⟩ ⟨fun s ⟨h1, c1, h3⟩ ↦ ?_, fun s ⟨h1, c1, h3⟩ ↦ ?_, trivial⟩
  · refine .done _ ⟨{
        pc := h3, rsp := h1.regs .rsp (.ptr 0 8) (by decide +kernel), df := h1.df.trans h.df, mem := ?_,
        vk := hv.frame hcap fun q hq ↦ Wins.off hx W h1 (by decide +kernel) hq,
        rbx := (h1.regs .rbx (.reg .rbx) (by decide +kernel)).trans h.rbx, rax := (h1.regs .rax (.reg .rax) (by decide +kernel)).trans h.rax,
        r13 := (h1.regs .r13 (.reg .rax) (by decide +kernel)).trans h.rax, r11 := (h1.regs .r11 (.load 0 72 8) (by decide +kernel)).trans (h.mem.load (by simp)),
        r15 := (h1.regs .r15 (.reg .r15) (by decide +kernel)).trans h.r15, r9 := (h1.regs .r9 (.reg .rbp) (by decide +kernel)).trans h.rbp,
        r12 := h1.regs .r12 (.lit 12297829382473034411) (by decide +kernel), rdx := (h1.regs .rdx (.load 0 64 8) (by decide +kernel)).trans (h.mem.load (by simp)),
        i1 := hi1, ile := Nat.le_of_lt hi, cap := hcap, jle := hj, c1 := Nat.succ_pos _, cle := by omega },
      (h1.regs .r14 (.reg .r14) (by decide +kernel)).trans h.r14, fun o ho ↦ (Wins.byte W h1 (lim := []) (by decide +kernel) fun _ h ↦ absurd h List.not_mem_nil).trans (h.tmp o ho)⟩
    exact h.mem.walk hx W h1 (lim := []) (by decide +kernel) (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) rfl fun _ h ↦ absurd h List.not_mem_nil
  · exfalso
    have := c1.1
    simp [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply] at this
    exact hne (ea.symm.trans this)

/-- **A full vector grows**: one segment end. -/
theorem grow (hx : x.Ok) (hp : Placed code k) (hst : ∀ s, ClaimNull (foldCalls k kn) s → x.stp s) (ht : t < x.y.gs.length) (hi : i < 64 * x.y.m t) (hfull : i = 64 * 2 ^ j)
    {End : List (BitVec 64 × Nat) → MachineState → Prop} {n : Nat} {st : MachineState} (h : AtTmp x k 114 bs0 d0 t V j i st)
    (next : ∀ V' s, AtTmp x k 77 bs0 d0 t V' (j + 1) i s → x.Go End n ((V', 24 * (64 * 2 ^ (j + 1))) :: bs0) s) :
    x.Go End (n + 1) ((V, 24 * (64 * 2 ^ j)) :: bs0) st := by
  have L := h.lp
  have hlt := L.vk.cap_lt
  have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hj1 : 64 * 2 ^ (j + 1) = 2 * (64 * 2 ^ j) := by rw [Nat.pow_succ]; omega
  have hjm : j + 1 ≤ Nat.clog 2 (x.y.m t) := (Nat.lt_clog_iff_pow_lt (by decide)).2 (by omega)
  have hz : i % 64 = 0 := by omega
  refine go_call ?_
  generalize hbs : (V, 24 * (64 * 2 ^ j)) :: bs0 = bs
  have hmem : (V, 24 * (64 * 2 ^ j)) ∈ bs := hbs ▸ List.mem_cons_self
  obtain ⟨R1, g1⟩ := hx.gotR (bs := bs) L.mem (g := "realloc") (by decide) (by decide)
  obtain ⟨R2, -⟩ := elR (bs := bs) hx L.mem ht hi
  have hl : gotLabel "realloc" = "realloc@GOTPCREL" := by decide
  have W : Wins x.w bs st.data.dmem [(x.B, 216), (gotAddr "realloc", 8), (x.y.elA t i, 24)] [1, 2] := winsRo hx L.mem (by simpa using ⟨R1, R2⟩) rfl
  generalize hE : wenv st.data [(x.B, 216), (gotAddr "realloc", 8), (x.y.elA t i, 24)] [1, 2] (Host.addrOf (k + 141)).toBitVec = E
  have edx : x.y.chA t (i / 64) 64 = x.y.elA t i + BitVec.ofInt 64 1536 := by
    unfold Lay.chA Lay.elA
    rw [show BitVec.ofInt 64 1536 = BitVec.ofNat 64 1536 by decide, add_off]
    exact congrArg (x.y.wp + BitVec.ofNat 64 ·) (by omega)
  have hm : Match E s114 st.data := by
    subst hE
    exact match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨frame_known L.rsp, h.r14, L.rdx.trans edx, L.r12, trivial⟩ ⟨by rw [← hl]; rfl, trivial⟩ trivial trivial
  have e15 : E.regs .r15 = BitVec.ofNat 64 (64 * 2 ^ j) := by subst hE; exact L.r15
  have eM : maxT.eval E = BitVec.ofNat 64 (64 * 2 ^ (j + 1)) := by rw [hj1]; exact maxT_eval (by omega) (by omega) e15
  have eS := sizeT_eval eM
  have eG : (Sym.load 1 0 8).eval E = (Kraken.label! "realloc").toBitVec := by subst hE; exact ldW rfl g1
  -- the vector has at most 8 slots' elements: its size does not overflow
  have hN : 64 * 2 ^ (j + 1) ≤ 512 := by
    have h1 : Nat.clog 2 (x.y.m t) ≤ 3 := Nat.clog_le_of_le_pow (hx.lay.ne ht).2
    have h2 : 2 ^ (j + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (Nat.le_trans hjm h1)
    omega
  have hov : (SBool.and (.not (.cmp .ult .W64 maxT (.lit 384307168202282325))) (.not (.cmp .eq .W64 maxT (.lit 384307168202282325)))).eval E = false := by
    have hlt : BitVec.ult (BitVec.ofNat 64 (64 * 2 ^ (j + 1))) (BitVec.ofNat 64 384307168202282325) = true := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 64 * 2 ^ (j + 1) < 2 ^ 64 by omega)]
      omega
    show (!(CmpOp.apply .ult .W64 (maxT.eval E) (BitVec.ofNat 64 384307168202282325)) && _) = false
    rw [eM]
    simp only [CmpOp.apply, low_W64, hlt, Bool.not_true, Bool.false_and]
  refine W.walk hp w114 (ret := (Host.addrOf (k + 141)).toBitVec) L.pc (hE ▸ hm) ⟨trivial, rfl, trivial, rfl, trivial⟩ ?_
  rw [hE]
  refine ⟨fun s ⟨_, c1, _⟩ ↦ absurd (hov.symm.trans c1.1) Bool.false_ne_true, fun s ⟨h1, c1, h3⟩ ↦ .done _ (.inr ?_),
    fun s ⟨_, c1, _⟩ ↦ absurd (hov.symm.trans c1.1) Bool.false_ne_true, fun s ⟨_, c1, _⟩ ↦ ?_, trivial⟩
  swap
  · -- fewer than 5 elements: not this vector
    exfalso
    have hM' : 64 * 2 ^ (j + 1) < 2 ^ 64 := by omega
    have := c1.2.1
    change (SBool.not (.cmp .ult .W64 maxT (.lit 5))).eval E = false at this
    simp only [SBool.eval, eM, CmpOp.apply, low_W64, Bool.not_eq_false', Sym.eval, BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat] at this
    rw [show Width.W64.bits = 64 from rfl] at this
    omega
  have hrsp : rspOf s.data = x.B := (h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (by subst hE; exact ptr0 _)
  have hdf : s.data.df = false := h1.df.trans (by subst hE; exact L.df)
  have hrdi : reg s.data .rdi = V := (h1.regs .rdi (.reg .r13) (by decide +kernel)).trans (by subst hE; exact L.r13)
  have hrsi : reg s.data .rsi = BitVec.ofNat 64 (24 * (64 * 2 ^ (j + 1))) := (h1.regs .rsi sizeT (by decide +kernel)).trans eS
  have hsz : (reg s.data .rsi).toNat = 24 * (64 * 2 ^ (j + 1)) := by rw [hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrbx : reg s.data .rbx = BitVec.ofNat 64 i := (h1.regs .rbx (.reg .rbx) (by decide +kernel)).trans (by subst hE; exact L.rbx)
  have hr15 : reg s.data .r15 = BitVec.ofNat 64 (64 * 2 ^ (j + 1)) := (h1.regs .r15 maxT (by decide +kernel)).trans eM
  have hrbp : reg s.data .rbp = x.y.nxt t (x.y.m t) := (h1.regs .rbp (.reg .r9) (by decide +kernel)).trans (by subst hE; exact L.r9)
  have hr14 : reg s.data .r14 = x.y.elA t i + BitVec.ofNat 64 24 := (h1.regs .r14 (.ptr 2 24) (by decide +kernel)).trans (by subst hE; rfl)
  have hF : Fm x ((64, x.y.chA t (i / 64) 64) :: (72, BitVec.ofNat 64 (24 * (i - 1))) :: (24, x.y.nxt t (i / 64 + 1)) :: taskL x t) s.data.dmem := by
    subst hE
    exact ((L.mem.walk hx W h1 (lim := [(0, 0, 8), (0, 64, 80)]) (by decide +kernel) (fun _ h ↦ h) rfl fun p hp h0 ↦
      absurd (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> rfl) h0).cons
        (stored h1 (v := .reg .r11) (by decide) (by decide +kernel) L.r11)).cons (stored h1 (v := .ptr 2 1536) (by decide) (by decide +kernel) edx.symm)
  have hT : ∀ o < 24, s.data.dmem.get? (x.B + BitVec.ofNat 64 (104 + o)) = some (eB (x.y.el t i) o) := fun o ho ↦ by
    subst hE
    refine (Wins.byte W h1 (lim := [(0, 0, 80)]) (by decide +kernel) fun p hp b n hg u _ h2 e ↦ ?_).trans (h.tmp o ho)
    cases List.mem_singleton.1 hp
    cases hg
    have h2 : u < 80 := h2
    have e1 := hx.fr_at (i := 104 + o) (by omega)
    rw [e, hx.fr_at (by omega)] at e1
    omega
  have hV : Vk x bs0 d0 t V (64 * 2 ^ j) i s.data.dmem := by
    subst hE
    exact L.vk.frame L.cap fun q hq ↦ Wins.off hx W h1 (by decide +kernel) hq
  have hret : retOf s.data = Host.addrOf (k + 141) := h3.2
  -- the state at the return
  have bk : ∀ {st' : MachineState} {bs' : List (BitVec 64 × Nat)}, CallBack x.S x.S' x.R x.W x.m0 bs' (fun _ ↦ False) s st' → AtBack x k t j i (reg st'.data .rax) st' :=
    fun {st' bs'} hc ↦ {
      pc := hc.pc.trans hret, rsp := by rw [hc.rsp, hrsp], df := hc.df, mem := hF.back hx (by simp [taskL]) hrsp hc, rbx := (hc.regs .rbx rfl).trans hrbx, rax := rfl,
      r15 := (hc.regs .r15 rfl).trans hr15, rbp := (hc.regs .rbp rfl).trans hrbp, r14 := (hc.regs .r14 rfl).trans hr14,
      tmp := fun o ho ↦ (frame_back hx hrsp hc (by omega)).trans (hT o ho) }
  refine .realloc (hx.heapCall hrsp (by call_rule hdf) hF.stk) (h3.1.trans (by rw [eG]; exact Int64.ofBitVec_toBitVec _)) hmem hrdi (by rw [hsz]; omega) fun st' bs' hr ↦ ?_
  rw [hsz] at hr
  rcases hr with ⟨h0, hc, -⟩ | ⟨hc, hB, -, hby, rfl⟩
  · have hb := bk hc
    rw [show reg st'.data .rax = 0 from h0] at hb
    exact go_run ((back_null hx hp hb).monoR fun _ h ↦ .inl (hst _ h))
  · have her : bs.erase (V, 24 * (64 * 2 ^ j)) = bs0 := by rw [← hbs]; exact List.erase_cons_head _ _
    rw [her] at hc hB ⊢
    refine go_run ((back_step hx hp (bk hc) L.i1 hi (by omega) hjm hB.ne ⟨hB.noWrap, fun u hu ↦ hB.off _ (inRange_of_lt _ hu), hB.mapped, fun u hu ↦ ?_,
      fun q hq hn hm ↦ (hc.mem q hq (fun hs ↦ hn (hx.low hrsp (by obtain ⟨-, -, -, h3⟩ := hx.B_toNat; omega) (LibcWitness.scratch_scratchRet hs)).1) id).trans
        (hV.kp q hq hn hm)⟩).monoR fun _ h ↦ .inr (next _ _ h))
    have := hby u (by rw [ProverAsm.Commit.X64.LeafHash.length_bytesOf]; exact Nat.lt_min.2 ⟨by show u < 24 * (64 * 2 ^ j); omega, by omega⟩)
    rw [this, ProverAsm.Commit.X64.LeafHash.getElem_bytesOf]
    show some ((s.data.dmem.get? (V + BitVec.ofNat 64 u)).getD 0) = _
    rw [hV.bytes u hu]
    rfl

/-- **The row's loop**, from `i` elements: one segment end for each doubling that is left. -/
theorem push_go (hx : x.Ok) (hp : Placed code k) (hst : ∀ s, ClaimNull (foldCalls k kn) s → x.stp s) (ht : t < x.y.gs.length) {End : List (BitVec 64 × Nat) → MachineState → Prop} {n : Nat}
    (fin : ∀ V j s, AtFull x k bs0 d0 t V j s → x.Go End n ((V, 24 * (64 * 2 ^ j)) :: bs0) s) : ∀ (N i : Nat) (V : BitVec 64) (j : Nat) (s : MachineState),
      64 * x.y.m t - i ≤ N → AtPush x k bs0 d0 t V j i s → x.Go End (n + (Nat.clog 2 (x.y.m t) - j)) ((V, 24 * (64 * 2 ^ j)) :: bs0) s := by
  intro N
  induction N with
  | zero =>
    intro i V j s hN h
    refine go_run ((push_step hx hp ht h).monoR fun s' h' ↦ .inr ?_)
    rcases h' with ⟨e, h'⟩ | ⟨hlt, -⟩
    · have hj : Nat.clog 2 (x.y.m t) ≤ j := Nat.clog_le_of_le_pow (by have := h.lp.cap; omega)
      rw [Nat.sub_eq_zero_of_le hj]
      exact fin V j s' h'
    · omega
  | succ N ih =>
    intro i V j s hN h
    refine go_run ((push_step hx hp ht h).monoR fun s' h' ↦ .inr ?_)
    rcases h' with ⟨e, h'⟩ | ⟨hlt, h'⟩
    · have hj : Nat.clog 2 (x.y.m t) ≤ j := Nat.clog_le_of_le_pow (by have := h.lp.cap; omega)
      rw [Nat.sub_eq_zero_of_le hj]
      exact fin V j s' h'
    have store : ∀ V j s, i < 64 * 2 ^ j → AtTmp x k 77 bs0 d0 t V j i s → x.Go End (n + (Nat.clog 2 (x.y.m t) - j)) ((V, 24 * (64 * 2 ^ j)) :: bs0) s := fun V j s hc h ↦
      go_run ((store_step hx hp hlt List.mem_cons_self hc h).monoR fun s1 h1 ↦ .inr (ih (i + 1) V j s1 (by omega) h1))
    refine go_run ((el_step hx hp ht hlt h').monoR fun s1 h1 ↦ .inr ?_)
    rcases h1 with ⟨hc, h1⟩ | ⟨hc, h1⟩
    · exact store V j s1 hc h1
    · have hj : j < Nat.clog 2 (x.y.m t) := (Nat.lt_clog_iff_pow_lt (by decide)).2 (by omega)
      rw [show Nat.clog 2 (x.y.m t) - j = Nat.clog 2 (x.y.m t) - (j + 1) + 1 by omega, ← Nat.add_assoc]
      exact grow hx hp hst ht hlt hc h1 fun V' s2 h2 ↦ store V' (j + 1) s2 (by rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := j); omega) h2

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFolds
