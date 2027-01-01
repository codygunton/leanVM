module

public import ProverX64V3Clmul.KeccakGkr.OpenFolds.Ctx
public import ProverX64V3Clmul.KeccakGkr.OpenFolds.Terms
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SeamsKeep
public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Values
public import ProverAsm.Model.KeccakGkr.Open.StepSums
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Fill
import ProverAsm.Heavy

/-!
# `step_sums`' folds: the row of a group

The row of group `t` is collected in a vector: `64` elements of each slot, from the weights of the group's window.

- `Vk`: the vector's block with its first elements, and the bytes that the claim held before the task as they were; `Vk.row`: with all of them it holds
  the row's bytes, as `BitFold::new` reads them; `callIn`: the call of `BitFold::new`.
- `elR`, `chunk_ok`: an element of the weights is a region that the claim only reads, and the code's checks of a slot's chunk pass.
- `moved`: bytes that a walk moves; `foldAt_move`: a `BitFold` whose 56 bytes are copied.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFolds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.BitFold (inRange_of_lt newStack tableBytes entryBytes outBytes CallIn CallOut new_go newLabel)
open ProverX64V3Clmul.KeccakGkr.Prove (FoldAt AgreeOn foldAt_keep)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (WinOk Wins RegOk wenv ldW ld at0 ptr0 add_off apart_of_off ofNat_inj rest_ok)
open LeanVM.Parameters (E)

@[expose] public section

/-- The slots of group `t`. -/
def Lay.m {K : Nat} (y : Lay K) (t : Nat) : Nat := (y.sl t).length

/-- Byte `u` of group `t`'s row. -/
def Lay.rb {K : Nat} (y : Lay K) (t u : Nat) : UInt8 := eB (y.el t (u / 24)) (u % 24)

/-- The place after `z` elements of slot `c`'s chunk of the weights. -/
def Lay.chA {K : Nat} (y : Lay K) (t c z : Nat) : BitVec 64 := y.wp (y.win t) + BitVec.ofNat 64 (24 * (64 * y.slot t c + z))

/-- The next slot's place. -/
def Lay.nxt {K : Nat} (y : Lay K) (t c : Nat) : BitVec 64 := y.sp t + BitVec.ofNat 64 (8 * c)

/-- **The row's vector**: the block of `cap` elements at `V`, off the bytes that the claim had with the blocks `bs0`; it holds the first `i`
elements of group `t`'s row; and those bytes, where they are data memory, are as in `d0`. -/
structure Vk [Kraken.Labels] {K : Nat} (x : Ctx K) (bs0 : List (BitVec 64 × Nat)) (d0 : DataMem) (t : Nat) (V : BitVec 64) (cap i : Nat) (d : DataMem) : Prop where
  nw : NoWrap V (24 * cap)
  off : ∀ u < 24 * cap, ¬ AllocRd x.S x.R x.W x.m0 bs0 (V + BitVec.ofNat 64 u)
  map : Mapped d V (24 * cap)
  bytes : ∀ u < 24 * i, d.get? (V + BitVec.ofNat 64 u) = some (x.y.rb t u)
  kp : ∀ q, AllocRd x.S x.R x.W x.m0 bs0 q → ¬ scratchRet x.m0 x.S q → (d0.get? q).isSome → d.get? q = d0.get? q

/-- The chunks of group `t`'s `BitFold`. -/
def Lay.nc {K : Nat} (y : Lay K) (t : Nat) : Nat := (y.row t).size / 8

/-- The blocks of its tables and of its nibbles' entries. -/
def Lay.tB {K : Nat} (y : Lay K) (t : Nat) (T : BitVec 64) : BitVec 64 × Nat := (T, tableBytes * y.nc t)
def Lay.nB {K : Nat} (y : Lay K) (t : Nat) (N : BitVec 64) : BitVec 64 × Nat := (N, entryBytes * (24 * y.nc t))

end

public section

/-- **Bytes that a walk moves**: byte `a + o` of region `r` is written from byte `a' + o` of region `r'` as the walk found it. -/
theorem moved [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r r' a a' n sz : Nat} {b b' : BitVec 64} (hr : env.regions[r]? = some (b, sz))
    (ha : a + n ≤ sz) (hb : env.base r' = b') (hf : ∀ o < n, findWrite r (a + o) S.mem = some (.load r' (a' + 8 * (o / 8)) 8, o % 8)) {f : Nat → UInt8}
    (h : ∀ o < n, env.mem0.get? (b' + BitVec.ofNat 64 (a' + o)) = some (f o)) : ∀ o < n, m.dmem.get? (b + BitVec.ofNat 64 (a + o)) = some (f o) := fun o ho ↦ by
  rw [hm.mem r b sz hr (a + o) (by omega), memByte, hf o ho]
  show some (Sym.byteOf (env.load r' (a' + 8 * (o / 8)) 8) (o % 8)) = _
  rw [byteOf_load (Nat.mod_lt _ (by decide)) (by decide), hb, show a' + 8 * (o / 8) + o % 8 = a' + o by omega, h o ho]
  rfl

/-- A `BitFold` whose 56 bytes are copied, its blocks as they were. -/
theorem foldAt_move {d d' : DataMem} {a a' T N : BitVec 64} {ws : Array E} (h : FoldAt d a ws T N)
    (ha : ∀ u < 56, d'.get? (a' + BitVec.ofNat 64 u) = d.get? (a + BitVec.ofNat 64 u)) (hT : AgreeOn d d' T (6216 * (ws.size / 8)))
    (hN : AgreeOn d d' N (64 * (24 * (ws.size / 8)))) : FoldAt d' a' ws T N := by
  have w : ∀ {o n : Nat}, o + 8 ≤ 56 → ProverAsm.Statement.Commit.UsizeAt d (a + BitVec.ofNat 64 o) n →
      ProverAsm.Statement.Commit.UsizeAt d' (a' + BitVec.ofNat 64 o) n := fun {o n} ho h ↦ ⟨h.1, fun u hu ↦ by
    have hu' : u < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hu
    rw [add_off, ha _ (by omega), ← add_off]
    exact h.2 u hu⟩
  have w0 : ∀ {n : Nat}, ProverAsm.Statement.Commit.UsizeAt d a n → ProverAsm.Statement.Commit.UsizeAt d' a' n := fun {n} h ↦ by
    have := w (o := 0) (n := n) (by decide) (by rwa [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a])
    rwa [show a' + BitVec.ofNat 64 0 = a' from BitVec.add_zero a'] at this
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨w0 h0, w (by decide) h1, w (by decide) h2, w (by decide) h3, w (by decide) h4, w (by decide) h5, w (by decide) h6, fun j hj v hv u hu ↦ ?_,
    fun e he hh hh' i hi ↦ (hN _ (by omega)).trans (h8 e he hh hh' i hi)⟩
  have hu' : u < 24 := by rwa [ProverX64V3Clmul.KeccakGkr.Prove.length_eToBytes] at hu
  have := h7 j hj v hv u hu
  rw [← this, add_off]
  exact hT _ (by omega)

theorem NewBlock.kept [Kraken.Labels] {S : Nat} {R W : BitVec 64 → Prop} {m : MachineData} {bs : List (BitVec 64 × Nat)} {d d' : DataMem} {p : BitVec 64} {n : Nat}
    (h : NewBlock S R W m bs d p n) (hm : ∀ i < n, (d'.get? (p + BitVec.ofNat 64 i)).isSome) : NewBlock S R W m bs d' p n := { h with mapped := hm }

/-- A vector of 64 elements or more asks for twice its space. -/
theorem maxT_eval [Kraken.Labels] {env : Env} {r : Reg64} {n : Nat} (h64 : 64 ≤ n) (hn : 2 * n < 2 ^ 64) (h : env.regs r = BitVec.ofNat 64 n) : (maxT r).eval env = BitVec.ofNat 64 (2 * n) := by
  have ea : (add64 (.reg r) (.lit 64)).eval env = BitVec.ofNat 64 (n + 64) := by
    simp only [add64, Sym.eval, BinOp.apply, low_W64, ext_W64, h]; rw [← BitVec.ofNat_add]
  have eb : (add64 (.reg r) (.reg r)).eval env = BitVec.ofNat 64 (2 * n) := by
    simp only [add64, Sym.eval, BinOp.apply, low_W64, ext_W64, h]; rw [← BitVec.ofNat_add, Nat.two_mul]
  have hc : (SBool.and (.not (.cmp .ult .W64 (add64 (.reg r) (.lit 64)) (add64 (.reg r) (.reg r))))
      (.not (.cmp .eq .W64 (add64 (.reg r) (.lit 64)) (add64 (.reg r) (.reg r))))).eval env = false := by
    simp only [SBool.eval, ea, eb, CmpOp.apply, low_W64]
    by_cases e : n = 64
    · subst e; decide
    · have : BitVec.ult (BitVec.ofNat 64 (n + 64)) (BitVec.ofNat 64 (2 * n)) = true := by
        rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn]; omega
      rw [this]; rfl
  unfold maxT
  rw [Sym.eval, hc]
  exact eb

theorem sizeT_eval [Kraken.Labels] {env : Env} {r : Reg64} {n : Nat} (h : (maxT r).eval env = BitVec.ofNat 64 n) : (sizeT r).eval env = BitVec.ofNat 64 (24 * n) := by
  simp only [sizeT, add64, mulL, Sym.eval, BinOp.apply, low_W64, ext_W64, h]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  omega

section
variable [Kraken.Labels] {K : Nat} {x : Ctx K} {bs bs0 : List (BitVec 64 × Nat)} {d0 : DataMem} {t : Nat} {V : BitVec 64} {cap i : Nat}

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
  exact rest_ok ha e1 (by omega) hn (by decide)

/-- The weights' length is a word. -/
theorem wt_lt (hx : x.Ok) (ht : t < x.y.gs.length) : (x.y.wt (x.y.win t)).size < 2 ^ 64 := by
  have := (hx.lay.wt _ (hx.lay.win t ht)).1
  unfold NoWrap at this
  omega

/-- Element `i` of the row is a region that the claim only reads. -/
theorem elR (hx : x.Ok) {l : List (Nat × BitVec 64)} {d : DataMem} (h : Fm x l d) {bs : List (BitVec 64 × Nat)} (ht : t < x.y.gs.length) (hi : i < 64 * x.y.m t) :
    RegOk x.w bs d (x.y.elA t i, 24) ∧ ∀ o < 24, d.get? (x.y.elA t i + BitVec.ofNat 64 o) = some (eB (x.y.el t i) o) := by
  obtain ⟨h1, h2⟩ := hx.lay.wt _ (hx.lay.win t ht)
  have hs := hx.lay.fit t ht (i / 64) (by unfold Lay.m at hi; omega)
  have hlt : 64 * x.y.slot t (i / 64) + i % 64 < (x.y.wt (x.y.win t)).size := by omega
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
  have h1 := (hx.lay.wt _ (hx.lay.win t ht)).1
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

omit [Kraken.Labels] in
/-- The row's elements, one by one. -/
theorem row_el (y : Lay K) {u : Nat} (hu : u < 64 * y.m t) : (y.row t).getD u 0 = y.el t u := by
  have := ProverAsm.Model.KeccakGkr.groupRow_getD (y.wt (y.win t)) (y.sl t) (i := u / 64) (z := u % 64) (by unfold Lay.m at hu; omega) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod] at this
  exact this

omit [Kraken.Labels] in
theorem row_len (y : Lay K) : (y.row t).toList.length = 64 * y.m t := by
  rw [Array.length_toList]
  exact ProverAsm.Model.KeccakGkr.size_groupRow _ _

/-- **The vector holds the row.** -/
theorem Vk.row {cap : Nat} {d : DataMem} (h : Vk x bs0 d0 t V cap (64 * x.y.m t) d) : BytesAt d V ((x.y.row t).toList.flatMap E.toBytes) := fun u hu ↦ by
  have hl : ((x.y.row t).toList.flatMap E.toBytes).length = 24 * (64 * x.y.m t) := by rw [ProverAsm.Bus.X64.LayoutTables.esBytes_length, row_len]
  have hu' : u < 24 * (64 * x.y.m t) := hl ▸ hu
  rw [h.bytes u hu']
  have hq : u / 24 < (x.y.row t).toList.length := by rw [row_len]; omega
  have e := ProverAsm.Bus.X64.BalanceCallees.FoldHalves.flatMap_toBytes_getElem (x.y.row t).toList hq (b := u % 24) (Nat.mod_lt _ (by decide))
  have e' : ((x.y.row t).toList.flatMap E.toBytes)[u] = (x.y.row t).toList[u / 24].toBytes[u % 24]'(by
      rw [ProverAsm.Bus.X64.LayoutTables.E_toBytes_length]; omega) := by
    rw [← e]; congr 1; omega
  have er : (x.y.row t).toList[u / 24] = x.y.el t (u / 24) := by
    rw [← row_el x.y (by omega), Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [← Array.length_toList]; exact hq)]
    simp
  rw [e']
  unfold Lay.rb eB
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ProverAsm.Bus.X64.LayoutTables.E_toBytes_length]; omega), Option.getD_some]
  simp only [er]

end

section
variable {K : Nat} [Host] {k : Nat} {x : Ctx K} {bs bs0 : List (BitVec 64 × Nat)} {d0 : DataMem} {t : Nat} {V : BitVec 64}

/-- A walk that writes only the frame keeps the bytes off the stack. -/
theorem Wins.off (hx : x.Ok) {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (h : Wins x.w bs m.dmem ((x.B, 216) :: rs) ro)
    {S : SState} (hm : Match (wenv m ((x.B, 216) :: rs) ro ret) S m') (hl : writesWithin S [(0, 0, 216)] = true) {q : BitVec 64} (hq : ¬ scratchRet x.m0 x.S q) :
    m'.dmem.get? q = m.dmem.get? q :=
  Wins.byte h hm hl fun p hp b n hg i _ h2 e ↦ by
    cases List.mem_singleton.1 hp
    cases hg
    exact hq (e ▸ hx.fr_stk h2)

/-- The frame's match, for the walks of the frame alone. -/
theorem frMatch {st : MachineState} (h : rspOf st.data = x.B + 8#64) {ret : BitVec 64} : Match (wenv st.data [(x.B, 216)] [] ret) frS st.data :=
  match_ofMachine_ro (ro := []) ⟨rfl, trivial⟩ ⟨frame_known h, trivial⟩ trivial trivial trivial

theorem winsFr (hx : x.Ok) {d : DataMem} {l : List (Nat × BitVec 64)} (h : Fm x l d) : Wins x.w bs d [(x.B, 216)] [] :=
  winsRo hx h (rs := []) (fun _ h ↦ absurd h List.not_mem_nil) rfl

omit [Host] in
/-- A block is one for a claim with fewer blocks. -/
theorem NewBlock.fewer [Kraken.Labels] {S : Nat} {R W : BitVec 64 → Prop} {m : MachineData} {bs bs' : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {n : Nat}
    (h : NewBlock S R W m bs d p n) (hs : ∀ b ∈ bs', b ∈ bs) : NewBlock S R W m bs' d p n := { h with off := fun q hq hr ↦ h.off q hq (hr.more hs) }

/-- **The call of `BitFold::new`**, for a claim whose vector `(V, 24 cap)` holds the row. -/
theorem callIn (hx : x.Ok) (ht : t < x.y.gs.length) {cap : Nat} {st : MachineState} {l : List (Nat × BitVec 64)} (hF : Fm x l st.data.dmem) (hrsp : rspOf st.data = x.B)
    (hdf : st.data.df = false) (hrdi : reg st.data .rdi = x.B + BitVec.ofNat 64 104) (hrsi : reg st.data .rsi = V)
    (hrdx : reg st.data .rdx = BitVec.ofNat 64 (64 * x.y.m t)) (hv : Vk x bs0 d0 t V cap (64 * x.y.m t) st.data.dmem) (hcap : 64 * x.y.m t ≤ cap) :
    CallIn x.rt x.S x.S' x.R x.W x.m0 ((V, 24 * cap) :: bs0) (x.y.row t).toList st.data := by
  have hlen := row_len (t := t) x.y
  have hm := (hx.lay.ne ht).1
  have hm' : (x.y.sl t).length = x.y.m t := rfl
  have hlt := hv.cap_lt
  have hroom := hx.room
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  have hnS : newStack x.S' = 6560 + x.S' := by unfold newStack BitFold.newFrame; rfl
  have lo : (rspOf st.data - BitVec.ofNat 64 (newStack x.S')).toNat = x.B.toNat - newStack x.S' := by rw [hrsp, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have nwS : NoWrap (rspOf st.data - BitVec.ofNat 64 (newStack x.S')) (newStack x.S' + 8) := by unfold NoWrap; omega
  have b104 := hx.fr_at (i := 104) (by decide)
  have nwO : NoWrap (x.B + BitVec.ofNat 64 104) outBytes := by unfold NoWrap outBytes; omega
  have ino : ∀ q, InRange (x.B + BitVec.ofNat 64 104) outBytes q → scratchRet x.m0 x.S q := fun q hq ↦ by
    obtain ⟨u, hu, rfl⟩ := addr_of_range ((Sym.inRange_iff nwO).1 hq).1 ((Sym.inRange_iff nwO).1 hq).2
    rw [add_off]; exact hx.fr_stk (by have : u < 56 := hu; omega)
  have gotno : ∀ g ∈ runtimeSyms, ∀ i < 8, ¬ scratchRet x.m0 x.S (gotAddr g + BitVec.ofNat 64 i) := fun g hg i hi hs ↦
    hx.got.2 _ hs g hg i hi (BitFold.start_in (by decide))
  refine { budget := hx.budget, stack := hx.stackOk hrsp hroom hF.stk, sub := fun q hq ↦ (hx.low hrsp hroom hq).1, df := hdf, align := ?_, rdx := ?_, w := ?_, wOff := ?_, wRd := ?_,
           out := ?_, outOff := ?_, outWr := ?_, outGot := ?_, outW := ?_, got := ?_, gotNw := fun g hg ↦ (hx.got.1 g hg).2,
           gotOff := fun g hg i hi hs ↦ gotno g hg i hi (hx.low hrsp hroom hs).1 }
  · have := hx.align; rw [hrsp]; omega
  · rw [hrdx, hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [hrsi]; exact hv.row
  · rw [hrsi, hlen]
    have := hv.nw
    unfold NoWrap at this
    refine ⟨by unfold NoWrap; omega, apart_of_off (by omega) (by omega) (fun u hu hs ↦ hv.stk (by omega) (hx.low hrsp hroom hs).1) nwS⟩
  · rw [hrsi, hlen]
    exact fun u hu ↦ .inr (.inr (.inr (.inr ⟨_, List.mem_cons_self, inRange_of_lt _ (by show u < 24 * cap; omega)⟩)))
  · rw [hrdi]; exact fun u hu ↦ by rw [add_off]; exact hF.map hx _ (by have : u < 56 := hu; omega)
  · rw [hrdi]; exact ⟨nwO, .inr (by rw [lo, b104]; omega)⟩
  · rw [hrdi]; exact fun u hu ↦ .inr (.inl (ino _ (inRange_of_lt _ hu)))
  · rw [hrdi]; exact fun g hg i hi hq ↦ gotno g hg i hi (ino _ hq)
  · rw [hrdi, hrsi, hlen]
    exact (apart_of_off (by omega) (by decide) (fun u hu hq ↦ hv.stk (by omega) (ino _ hq)) nwO).symm
  · intro g hg
    have hg' := BitFold.gotSyms_sub hg
    exact (hx.got.1 g hg').1.of_agree fun i hi ↦ hF.fix _ (.inr ⟨g, hg', by revert g; decide, inRange_of_lt _ hi⟩)

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFolds
