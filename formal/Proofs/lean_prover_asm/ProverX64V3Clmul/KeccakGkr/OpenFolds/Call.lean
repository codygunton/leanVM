module

public import ProverX64V3Clmul.KeccakGkr.OpenFolds.Grow
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SeamsKeep
public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Values
public import ProverAsm.Model.KeccakGkr.Open.StepSums
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge.Spec
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Fill
public import ProverAsm.Runtime.X64.CallRule
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure0
public meta import ProverX64V3Clmul.KeccakGkr.OpenFolds.Walks
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `step_sums`' folds: from a complete row to the group's `BitFold` in the output

- `Vk.row`: the vector holds the row's bytes, as `BitFold::new` reads them.
- `fold_step`: to the call of `BitFold::new`; `fold_go`: the call; `free_go`: the call of `free` for the vector; `store_go`: the `BitFold` to the
  group's place in the output.
- `full_go`: all of it, three segment ends.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFolds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure0
open ProverX64V3Clmul.BitFold (inRange_of_lt newStack tableBytes entryBytes outBytes CallIn CallOut new_go newLabel)
open ProverX64V3Clmul.KeccakGkr.Prove (FoldAt AgreeOn foldAt_keep)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (WinOk Wins RegOk wenv ldW ld at0 ptr0 add_off apart_of_off ofNat_inj)
open LeanVM.Parameters (E)

@[expose] public section

/-- The chunks of group `t`'s `BitFold`. -/
def Lay.nc (y : Lay) (t : Nat) : Nat := (y.row t).size / 8

/-- The blocks of its tables and of its nibbles' entries. -/
def Lay.tB (y : Lay) (t : Nat) (T : BitVec 64) : BitVec 64 × Nat := (T, tableBytes * y.nc t)
def Lay.nB (y : Lay) (t : Nat) (N : BitVec 64) : BitVec 64 × Nat := (N, entryBytes * (24 * y.nc t))

/-- **After `BitFold::new`**: the result in the frame (`155`), and the vector still there; `159` when it is freed. -/
structure AtNew [Host] (x : Ctx) (k p : Nat) (bs0 : List (BitVec 64 × Nat)) (d0 : DataMem) (t : Nat) (T N : BitVec 64) (st : MachineState) : Prop
    extends At x k p (taskL x t) st where
  r15 : reg st.data .r15 = BitVec.ofNat 64 t
  r12 : reg st.data .r12 = third
  fold : FoldAt st.data.dmem (x.B + BitVec.ofNat 64 104) (x.y.row t) T N
  blockT : NewBlock x.S x.R x.W x.m0 bs0 st.data.dmem T (tableBytes * x.y.nc t)
  blockN : NewBlock x.S x.R x.W x.m0 (x.y.tB t T :: bs0) st.data.dmem N (entryBytes * (24 * x.y.nc t))
  kp : ∀ q, AllocRd x.S x.R x.W x.m0 bs0 q → ¬ scratchRet x.m0 x.S q → (d0.get? q).isSome → st.data.dmem.get? q = d0.get? q

/-- **A finished task**: the next one's head (`17`) or the epilogue (`176`), with the group's `BitFold` in the output. -/
structure AtDone [Host] (x : Ctx) (k : Nat) (bs0 : List (BitVec 64 × Nat)) (d0 : DataMem) (t : Nat) (T N : BitVec 64) (st : MachineState) : Prop where
  next : t + 1 = x.stop ∧ At x k 176 [] st ∨ t + 1 ≠ x.stop ∧ At x k 17 [] st ∧ reg st.data .r15 = BitVec.ofNat 64 (t + 1) ∧ reg st.data .rdi = x.y.clo ∧
    reg st.data .r12 = third
  fold : FoldAt st.data.dmem (x.y.outA t) (x.y.row t) T N
  outM : Mapped st.data.dmem (x.y.outA t) 56
  blockT : NewBlock x.S x.R x.W x.m0 bs0 st.data.dmem T (tableBytes * x.y.nc t)
  blockN : NewBlock x.S x.R x.W x.m0 (x.y.tB t T :: bs0) st.data.dmem N (entryBytes * (24 * x.y.nc t))
  kp : ∀ q, AllocRd x.S x.R x.W x.m0 bs0 q → ¬ scratchRet x.m0 x.S q → (d0.get? q).isSome → ¬ InRange (x.y.outA t) 56 q → st.data.dmem.get? q = d0.get? q

end

sym_walk w171 := run code jt [] 171 frS
sym_walk w155 := run code jt [159] 155 s155
sym_walk w159 := run code jt [17, 176] 159 s159

public section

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

section
variable [Kraken.Labels] {x : Ctx} {bs0 : List (BitVec 64 × Nat)} {d0 : DataMem} {t : Nat} {V : BitVec 64}

omit [Kraken.Labels] in
/-- The row's elements, one by one. -/
theorem row_el (y : Lay) {u : Nat} (hu : u < 64 * y.m t) : (y.row t).getD u 0 = y.el t u := by
  have := ProverAsm.Model.KeccakGkr.groupRow_getD y.wt (y.sl t) (i := u / 64) (z := u % 64) (by unfold Lay.m at hu; omega) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod] at this
  exact this

omit [Kraken.Labels] in
theorem row_len (y : Lay) : (y.row t).toList.length = 64 * y.m t := by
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
variable [Host] {k kn : Nat} {x : Ctx} {bs0 : List (BitVec 64 × Nat)} {d0 : DataMem} {t : Nat} {V T N : BitVec 64} {j : Nat}
  {End : List (BitVec 64 × Nat) → MachineState → Prop} {n : Nat}

/-- **The `BitFold` to the output**, and the loop's test. -/
theorem store_go (hx : x.Ok) (hp : Placed code k) (hs : x.start ≤ t) (ht : t < x.stop) (hd0 : Mapped d0 (x.y.outA t) 56) {bs : List (BitVec 64 × Nat)} {st : MachineState}
    (h : AtNew x k 159 bs0 d0 t T N st) : Eventually (x.w.tr bs) (AtDone x k bs0 d0 t T N) st := by
  have hle := hx.le
  have o2 := (hx.out t hs ht).2
  have o3 : NoWrap (x.y.outA t) 56 := by
    have := hx.outNw
    unfold NoWrap at this ⊢
    unfold Lay.outA
    rw [Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  have hstop : x.stop < 2 ^ 64 := by rw [← hx.rdx]; exact BitVec.isLt _
  have R : RegOk x.w bs st.data.dmem (x.y.outA t, 56) :=
    ⟨Nat.succ_pos _, fun u hu ↦ by rw [h.kp _ (.inr (.inl (o2 u hu))) (hx.wstk _ (o2 u hu)) (hd0 u hu)]; exact hd0 u hu, o3, fun u hu ↦ .inr (.inl (o2 u hu)), fun u hu ↦ hx.wstk _ (o2 u hu)⟩
  have W : Wins x.w bs st.data.dmem [(x.B, 216), (x.y.outA t, 56)] [] := by
    refine wins hx h.mem (by simpa using R) fun u r hu ↦ .inr ?_
    cases u with
    | zero =>
      cases hu
      refine ⟨fun o ho ↦ .inl (o2 o ho), fun v r' hv hr' ↦ ?_⟩
      cases v with
      | zero => exact absurd rfl hv
      | succ v => cases hr'
    | succ u => cases hu
  have e80 : (Sym.load 0 80 8).eval (wenv st.data [(x.B, 216), (x.y.outA t, 56)] [] 0) = x.y.buf := h.mem.load (by simp [taskL])
  have e56 : (Sym.load 0 56 8).eval (wenv st.data [(x.B, 216), (x.y.outA t, 56)] [] 0) = BitVec.ofNat 64 x.stop := h.mem.load (by simp [Ctx.base])
  have e48 : (Sym.load 0 48 8).eval (wenv st.data [(x.B, 216), (x.y.outA t, 56)] [] 0) = x.y.clo := h.mem.load (by simp [Ctx.base])
  have e15 : (wenv st.data [(x.B, 216), (x.y.outA t, 56)] [] 0).regs .r15 = BitVec.ofNat 64 t := h.r15
  have hm : Match (wenv st.data [(x.B, 216), (x.y.outA t, 56)] [] 0) s159 st.data := by
    have a1 : outT.eval (wenv st.data [(x.B, 216), (x.y.outA t, 56)] [] 0) = x.y.outA t + BitVec.ofInt 64 0 := by
      have e80' : (wenv st.data [(x.B, 216), (x.y.outA t, 56)] [] 0).load 0 80 8 = x.y.buf := e80
      simp only [outT, add64, mulL, Sym.eval, BinOp.apply, low_W64, ext_W64, e80', e15, ptr0]
      rw [← BitVec.ofNat_mul, Nat.mul_comm]
      rfl
    exact match_ofMachine_ro (ro := []) ⟨rfl, rfl, trivial⟩ ⟨frame_known h.rsp, trivial⟩ trivial trivial ⟨a1, trivial⟩
  have inc : (Sym.bin .add .W64 (.reg .r15) (.lit 1)).eval (wenv st.data [(x.B, 216), (x.y.outA t, 56)] [] 0) = BitVec.ofNat 64 (t + 1) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, e15]; rw [← BitVec.ofNat_add]
  -- what both leaves show
  have fin : ∀ {S : SState} {s : MachineState}, Match (wenv st.data [(x.B, 216), (x.y.outA t, 56)] [] 0) S s.data → writesWithin S [(1, 0, 56)] = true →
      (∀ o < 56, findWrite 1 (0 + o) S.mem = some (.load 0 (104 + 8 * (o / 8)) 8, o % 8)) →
      Fm x [] s.data.dmem ∧ FoldAt s.data.dmem (x.y.outA t) (x.y.row t) T N ∧ NewBlock x.S x.R x.W x.m0 bs0 s.data.dmem T (tableBytes * x.y.nc t) ∧
        NewBlock x.S x.R x.W x.m0 (x.y.tB t T :: bs0) s.data.dmem N (entryBytes * (24 * x.y.nc t)) ∧
        ∀ q, AllocRd x.S x.R x.W x.m0 bs0 q → ¬ scratchRet x.m0 x.S q → (d0.get? q).isSome → ¬ InRange (x.y.outA t) 56 q → s.data.dmem.get? q = d0.get? q := fun {S s} h1 hl hf ↦ by
    have same : ∀ q, ¬ InRange (x.y.outA t) 56 q → s.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
      Wins.byte W h1 hl fun p hp b n hg o _ h2 e ↦ by
        cases List.mem_singleton.1 hp
        cases hg
        exact hq (e ▸ inRange_of_lt _ h2)
    have wo : ∀ q, InRange (x.y.outA t) 56 q → x.W q := fun q hq ↦ by
      obtain ⟨u, hu, rfl⟩ := addr_of_range ((Sym.inRange_iff o3).1 hq).1 ((Sym.inRange_iff o3).1 hq).2
      exact o2 u hu
    have sT : ∀ u < tableBytes * x.y.nc t, s.data.dmem.get? (T + BitVec.ofNat 64 u) = st.data.dmem.get? (T + BitVec.ofNat 64 u) := fun u hu ↦
      same _ fun hq ↦ h.blockT.off _ (inRange_of_lt _ hu) (.inr (.inl (wo _ hq)))
    have sN : ∀ u < entryBytes * (24 * x.y.nc t), s.data.dmem.get? (N + BitVec.ofNat 64 u) = st.data.dmem.get? (N + BitVec.ofNat 64 u) := fun u hu ↦
      same _ fun hq ↦ h.blockN.off _ (inRange_of_lt _ hu) (.inr (.inl (wo _ hq)))
    refine ⟨h.mem.walk hx W h1 hl (fun _ h ↦ absurd h List.not_mem_nil) rfl fun p hp _ b n hg o ho ↦ ?_, foldAt_move h.fold (fun u hu ↦ ?_) sT sN,
      NewBlock.kept h.blockT fun u hu ↦ by rw [sT u hu]; exact h.blockT.mapped u hu, NewBlock.kept h.blockN fun u hu ↦ by rw [sN u hu]; exact h.blockN.mapped u hu,
      fun q hq hn hm hw ↦ (same q hw).trans (h.kp q hq hn hm)⟩
    · cases List.mem_singleton.1 hp
      cases hg
      exact ⟨fun hf ↦ (hx.fix _ hf).2 (o2 o ho), hx.wstk _ (o2 o ho)⟩
    · have hf0 : ∀ o < 56, st.data.dmem.get? (x.B + BitVec.ofNat 64 (104 + o)) = some ((st.data.dmem.get? (x.B + BitVec.ofNat 64 (104 + o))).getD 0) := fun o ho ↦ by
        have := h.mem.map hx (104 + o) (by omega)
        cases e : st.data.dmem.get? (x.B + BitVec.ofNat 64 (104 + o)) with
        | none => rw [e] at this; cases this
        | some b => rfl
      have := moved (r := 1) (r' := 0) (a := 0) (a' := 104) (n := 56) (sz := 56) (b := x.y.outA t) (b' := x.B) h1 rfl (by decide) rfl hf hf0 u hu
      rw [Nat.zero_add] at this
      rw [this, add_off, ← hf0 u hu]
  refine W.walk hp w159 (ret := 0) h.pc hm ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨h1, c1, h3⟩ ↦ .done _ ?_, fun s ⟨h1, c1, h3⟩ ↦ .done _ ?_, trivial⟩
  · obtain ⟨f1, f2, f3, f4, f5⟩ := fin h1 (by decide +kernel) (by decide +kernel)
    refine ⟨.inr ⟨fun e ↦ ?_, ⟨h3, h1.regs .rsp (.ptr 0 8) (by decide +kernel), h1.df.trans h.df, f1⟩, (h1.regs .r15 (.bin .add .W64 (.reg .r15) (.lit 1)) (by decide +kernel)).trans inc,
      (h1.regs .rdi (.load 0 48 8) (by decide +kernel)).trans e48, (h1.regs .r12 (.reg .r12) (by decide +kernel)).trans h.r12⟩, f2, fun u hu ↦ h1.kept_ro W.wf _ (R.mapped u hu), f3, f4, f5⟩
    have := c1.1
    simp only [SBool.eval, inc, e56, e, CmpOp.apply] at this
    simp at this
  · obtain ⟨f1, f2, f3, f4, f5⟩ := fin h1 (by decide +kernel) (by decide +kernel)
    refine ⟨.inl ⟨?_, ⟨h3, h1.regs .rsp (.ptr 0 8) (by decide +kernel), h1.df.trans h.df, f1⟩⟩, f2, fun u hu ↦ h1.kept_ro W.wf _ (R.mapped u hu), f3, f4, f5⟩
    have := c1.1
    simp only [SBool.eval, inc, e56, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at this
    exact ofNat_inj (by omega) hstop this

/-- **The vector is freed**: one segment end. -/
theorem free_go (hx : x.Ok) (hp : Placed code k) {cap : Nat} {st : MachineState} (h : AtNew x k 155 bs0 d0 t T N st) (hr13 : reg st.data .r13 = V)
    (hr14 : low .W8 (reg st.data .r14) = 0) (hV : ∀ b ∈ [x.y.nB t N, x.y.tB t T], b ≠ (V, 24 * cap))
    (next : ∀ s, AtNew x k 159 bs0 d0 t T N s → x.Go End n (x.y.nB t N :: x.y.tB t T :: bs0) s) :
    x.Go End (n + 1) (x.y.nB t N :: x.y.tB t T :: (V, 24 * cap) :: bs0) st := by
  refine go_call ?_
  have her : (x.y.nB t N :: x.y.tB t T :: (V, 24 * cap) :: bs0).erase (V, 24 * cap) = x.y.nB t N :: x.y.tB t T :: bs0 := by
    rw [List.erase_cons_tail (by simpa using hV (x.y.nB t N) (by simp)), List.erase_cons_tail (by simpa using hV (x.y.tB t T) (by simp)), List.erase_cons_head]
  generalize hbs : x.y.nB t N :: x.y.tB t T :: (V, 24 * cap) :: bs0 = bs at her
  have hmem : (V, 24 * cap) ∈ bs := by rw [← hbs]; simp
  obtain ⟨R1, g1⟩ := hx.gotR (bs := bs) h.mem (g := "free") (by decide) (by decide)
  have hl : gotLabel "free" = "free@GOTPCREL" := by decide
  have W : Wins x.w bs st.data.dmem [(x.B, 216), (gotAddr "free", 8)] [1] := winsRo hx h.mem (by simpa using R1) rfl
  have hm : Match (wenv st.data [(x.B, 216), (gotAddr "free", 8)] [1] (Host.addrOf (k + 159)).toBitVec) s155 st.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨frame_known h.rsp, trivial⟩ ⟨by rw [← hl]; rfl, trivial⟩ trivial trivial
  have eG : (Sym.load 1 0 8).eval (wenv st.data [(x.B, 216), (gotAddr "free", 8)] [1] (Host.addrOf (k + 159)).toBitVec) = (Kraken.label! "free").toBitVec := ldW rfl g1
  have e14 : low .W8 ((wenv st.data [(x.B, 216), (gotAddr "free", 8)] [1] (Host.addrOf (k + 159)).toBitVec).regs .r14) = 0 := hr14
  refine W.walk hp w155 h.pc hm ⟨trivial, rfl, trivial⟩ ⟨fun s ⟨_, c1, _⟩ ↦ ?_, fun s ⟨h1, _, h3⟩ ↦ .done _ (.inr ?_), trivial⟩
  · exfalso
    have := c1.1
    simp only [SBool.eval, Sym.eval, BinOp.apply, e14, CmpOp.apply] at this
    revert this
    decide
  have hrsp : rspOf s.data = x.B := (h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _)
  have hF : Fm x (taskL x t) s.data.dmem := h.mem.walk hx W h1 (lim := [(0, 0, 8)]) (by decide +kernel) (fun _ h ↦ h) rfl
    fun p hp h0 ↦ absurd (by cases List.mem_singleton.1 hp; rfl) h0
  have hoff : ∀ q, ¬ scratchRet x.m0 x.S q → s.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ Wins.off hx W h1 (by decide +kernel) hq
  have hfr : ∀ u, 8 ≤ u → u < 216 → s.data.dmem.get? (x.B + BitVec.ofNat 64 u) = st.data.dmem.get? (x.B + BitVec.ofNat 64 u) := fun u hu hu' ↦
    Wins.byte W h1 (lim := [(0, 0, 8)]) (by decide +kernel) fun p hp b n hg v _ h2 e ↦ by
      cases List.mem_singleton.1 hp
      cases hg
      have h2 : v < 8 := h2
      have e1 := hx.fr_at hu'
      rw [e, hx.fr_at (by omega)] at e1
      omega
  refine .free (hx.heapCall hrsp (by call_rule h1.df.trans h.df) hF.stk) (h3.1.trans (by rw [eG]; exact Int64.ofBitVec_toBitVec _)) hmem
    ((h1.regs .rdi (.reg .r13) (by decide +kernel)).trans hr13) fun st' hc ↦ ?_
  rw [her] at hc ⊢
  have low : ∀ q, ¬ scratchRet x.m0 x.S q → ¬ scratch s.data x.S' q := fun q hq hs ↦
    hq (hx.low hrsp (by obtain ⟨-, -, -, h3⟩ := hx.B_toNat; omega) (LibcWitness.scratch_scratchRet hs)).1
  have own : ∀ q, AllocRd x.S x.R x.W x.m0 (x.y.nB t N :: x.y.tB t T :: bs0) q → ¬ scratchRet x.m0 x.S q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq hn ↦
    (hc.mem q hq (low q hn) id).trans (hoff q hn)
  have sT : ∀ u < tableBytes * x.y.nc t, st'.data.dmem.get? (T + BitVec.ofNat 64 u) = st.data.dmem.get? (T + BitVec.ofNat 64 u) := fun u hu ↦
    own _ (.inr (.inr (.inr (.inr ⟨x.y.tB t T, by simp, inRange_of_lt _ hu⟩)))) fun hs ↦ h.blockT.off _ (inRange_of_lt _ hu) (.inr (.inr (.inl hs)))
  have sN : ∀ u < entryBytes * (24 * x.y.nc t), st'.data.dmem.get? (N + BitVec.ofNat 64 u) = st.data.dmem.get? (N + BitVec.ofNat 64 u) := fun u hu ↦
    own _ (.inr (.inr (.inr (.inr ⟨x.y.nB t N, by simp, inRange_of_lt _ hu⟩)))) fun hs ↦ h.blockN.off _ (inRange_of_lt _ hu) (.inr (.inr (.inl hs)))
  exact next st' {
    pc := hc.pc.trans h3.2, rsp := by rw [hc.rsp, hrsp], df := hc.df, mem := hF.back hx (by simp [taskL]) hrsp hc,
    r15 := (hc.regs .r15 rfl).trans ((h1.regs .r15 (.reg .r15) (by decide +kernel)).trans h.r15),
    r12 := (hc.regs .r12 rfl).trans ((h1.regs .r12 (.reg .r12) (by decide +kernel)).trans h.r12),
    fold := foldAt_move h.fold (fun u hu ↦ by rw [add_off]; exact (frame_back hx hrsp hc (by omega)).trans (hfr _ (by omega) (by omega))) sT sN,
    blockT := NewBlock.kept h.blockT fun u hu ↦ by rw [sT u hu]; exact h.blockT.mapped u hu,
    blockN := NewBlock.kept h.blockN fun u hu ↦ by rw [sN u hu]; exact h.blockN.mapped u hu,
    kp := fun q hq hn hm ↦ (own q (hq.more fun b hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) hn).trans (h.kp q hq hn hm) }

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

/-- **From the complete row to the finished task**: `BitFold::new`'s two calls of `malloc`, and `free`. -/
theorem full_go (hx : x.Ok) (hp : Placed code k) (hpn : Placed Field.BitFoldNew.code kn)
    (hst : ∀ s, ClaimNull (foldCalls k kn) s → x.stp s) (hs : x.start ≤ t) (ht : t < x.stop) (hd0 : Mapped d0 (x.y.outA t) 56)
    (hold : ∀ b ∈ bs0, ∀ q, InRange b.1 b.2 q → ¬ x.Fix q) {st : MachineState} (h : AtFull x k bs0 d0 t V j st) (next : ∀ T N s, AtDone x k bs0 d0 t T N s → x.Go End n (x.y.nB t N :: x.y.tB t T :: bs0) s) :
    x.Go End (n + 3) ((V, 24 * (64 * 2 ^ j)) :: bs0) st := by
  have ht' : t < x.y.gs.length := Nat.lt_of_lt_of_le ht hx.le
  have hlt := h.vk.cap_lt
  have hcap : 64 * x.y.m t ≤ 64 * 2 ^ j := h.cap
  have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hroom := hx.room
  have hncl : (x.y.row t).toList.length / 8 = x.y.nc t := by rw [Array.length_toList]; rfl
  have W := winsFr (bs := (V, 24 * (64 * 2 ^ j)) :: bs0) hx h.mem
  refine go_run (W.walk hp w171 (ret := (Host.addrOf (k + 155)).toBitVec) h.pc (frMatch h.rsp) ⟨rfl, trivial⟩ ⟨fun s ⟨h1, _, h3⟩ ↦ .done _ (.inr ?_), trivial⟩)
  have e15 : (wenv st.data [(x.B, 216)] [] (Host.addrOf (k + 155)).toBitVec).regs .r15 = BitVec.ofNat 64 (64 * 2 ^ j) := h.r15
  have hrsp : rspOf s.data = x.B := (h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _)
  have hdf : s.data.df = false := h1.df.trans h.df
  have hrdi : reg s.data .rdi = x.B + BitVec.ofNat 64 104 := h1.regs .rdi (.ptr 0 104) (by decide +kernel)
  have hrsi : reg s.data .rsi = V := (h1.regs .rsi (.reg .r13) (by decide +kernel)).trans h.r13
  have hrdx : reg s.data .rdx = BitVec.ofNat 64 (64 * x.y.m t) := (h1.regs .rdx (.reg .rbx) (by decide +kernel)).trans h.rbx
  have hr13 : reg s.data .r13 = V := (h1.regs .r13 (.reg .r13) (by decide +kernel)).trans h.r13
  have hr12 : reg s.data .r12 = third := (h1.regs .r12 (.reg .r12) (by decide +kernel)).trans h.r12
  have hr15 : reg s.data .r15 = BitVec.ofNat 64 t := (h1.regs .r15 (.load 0 40 8) (by decide +kernel)).trans (h.mem.load (by simp [taskL]))
  have hr14 : low .W8 (reg s.data .r14) = 0 := by
    have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0)).eval (wenv st.data [(x.B, 216)] [] (Host.addrOf (k + 155)).toBitVec) = false := by
      refine Bool.eq_false_iff.2 fun e ↦ ?_
      have : BitVec.ofNat 64 (64 * 2 ^ j) = BitVec.ofNat 64 0 := e15.symm.trans (SlotSlices.test_zero e)
      have := ofNat_inj (by omega) (by decide) this
      omega
    have := h1.regs .r14 (.bin .merge .W8 (.reg .r14) (.ite (.cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0)) (.lit 1) (.lit 0))) (by decide +kernel)
    show low .W8 (s.data.regs.get64 .r14) = 0
    rw [this, Sym.eval, Sym.eval, Sym.eval, hz]
    exact ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge.low8_merge _ _
  have hF : Fm x (taskL x t) s.data.dmem := h.mem.walk hx W h1 (lim := [(0, 0, 8)]) (by decide +kernel) (fun _ h ↦ h) rfl
    fun p hp h0 ↦ absurd (by cases List.mem_singleton.1 hp; rfl) h0
  have hv : Vk x bs0 d0 t V (64 * 2 ^ j) (64 * x.y.m t) s.data.dmem := h.vk.frame hcap fun q hq ↦ Wins.off hx W h1 (by decide +kernel) hq
  have C := callIn hx ht' hF hrsp hdf hrdi hrsi hrdx hv hcap
  have hpc : s = ⟨s.data, Host.addrOf kn⟩ := by
    have : s.pc = Host.addrOf kn := h3.1.trans ((hpn.label (j := 0) (by rfl)).trans (by rw [Nat.add_zero]))
    rw [← this]
  rw [hpc]
  have hrows : (x.y.row t).toList.length = 8 * ((x.y.row t).toList.length / 8) ∧ (x.y.row t).toList.length / 8 ∈ BitFold.chunkCounts := by
    have := hx.lay.count t ht'
    change x.y.m t ∈ _ at this
    rw [row_len]
    simp only [BitFold.chunkCounts, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    omega
  refine new_go (k := n + 1) hpn C hrows (fun st h ↦ hst st (h.mono fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) (fun _ _ ↦ trivial) fun s' T N O ↦ ?_
  have hfold := O.fold
  rw [hrdi, Array.toArray_toList] at hfold
  have hT := O.blockT
  have hN := O.blockN
  rw [hncl] at hT hN ⊢
  -- the bytes of the claim that the call leaves
  have low : ∀ q, scratch s.data (newStack x.S') q → scratchRet x.m0 x.S q := fun q hq ↦ (hx.low hrsp hroom (LibcWitness.scratch_scratchRet hq)).1
  have nwO : NoWrap (x.B + BitVec.ofNat 64 104) outBytes := by rw [← hrdi]; exact C.outOff.1
  have ino : ∀ q, InRange (reg s.data .rdi) outBytes q → ∃ u, 104 ≤ u ∧ u < 160 ∧ q = x.B + BitVec.ofNat 64 u := fun q hq ↦ by
    rw [hrdi] at hq
    obtain ⟨u, hu, rfl⟩ := addr_of_range ((Sym.inRange_iff nwO).1 hq).1 ((Sym.inRange_iff nwO).1 hq).2
    exact ⟨104 + u, by omega, by have : u < 56 := hu; omega, add_off _ _ _⟩
  have fr : ∀ u, u < 216 → (u < 104 ∨ 160 ≤ u) → s'.data.dmem.get? (x.B + BitVec.ofNat 64 u) = s.data.dmem.get? (x.B + BitVec.ofNat 64 u) := fun u hu hu' ↦
    O.same _ (.inr (.inr (.inl (hx.fr_stk hu)))) (fun hs ↦ (hx.low hrsp hroom (LibcWitness.scratch_scratchRet hs)).2 hs u hu rfl) (fun hq ↦ by
      obtain ⟨v, h1, h2, e⟩ := ino _ hq
      have := hx.fr_at hu
      rw [e, hx.fr_at (by omega)] at this
      omega) (hF.stk _ (hx.fr_stk hu))
  have hF' : Fm x (taskL x t) s'.data.dmem := by
    refine hF.step (fun q hq hs ↦ O.kept q (.inr (.inr (.inl hq))) hs) (fun q hq ↦ O.fixed q hq.rd ?_) (fun _ h ↦ h) fun u hu ↦ ?_
    · rintro (h1 | h1 | ⟨b, hb, h1⟩)
      · exact (hx.fix q hq).2 h1
      · exact (hx.fix q hq).1 h1
      · rcases List.mem_cons.1 hb with rfl | hb
        · obtain ⟨u, hu, rfl⟩ := addr_of_range ((Sym.inRange_iff hv.nw).1 h1).1 ((Sym.inRange_iff hv.nw).1 h1).2
          exact hv.off u hu hq.rd
        · exact hold b hb q h1 hq
    · have : u < 216 ∧ (u < 104 ∨ 160 ≤ u) := by
        rcases hu with hu | ⟨p, hp, h1, h2⟩
        · exact ⟨hu.2, .inr (by omega)⟩
        · simp only [Ctx.base, taskL, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at h1 h2; omega)
      exact fr u this.1 this.2
  have hA : AtNew x k 155 bs0 d0 t T N s' := {
    pc := O.pc.trans h3.2, rsp := by rw [O.rsp, hrsp], df := O.df, mem := hF', r15 := (O.regs .r15 rfl).trans hr15, r12 := (O.regs .r12 rfl).trans hr12,
    fold := hfold, blockT := NewBlock.fewer hT fun b hb ↦ List.mem_cons_of_mem _ hb,
    blockN := NewBlock.fewer hN fun b hb ↦ (List.mem_cons.1 hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb),
    kp := fun q hq hn hm ↦ by
      have e := hv.kp q hq hn hm
      exact (O.same q (hq.more fun b hb ↦ List.mem_cons_of_mem _ hb) (fun hs ↦ hn (low q hs)) (fun hi ↦ by
        obtain ⟨u, -, hu, rfl⟩ := ino q hi
        exact hn (hx.fr_stk (by omega))) (by rw [e]; exact hm)).trans e }
  have inV : ∀ {bs : List (BitVec 64 × Nat)}, (V, 24 * (64 * 2 ^ j)) ∈ bs → AllocRd x.S x.R x.W x.m0 bs V := fun hb ↦
    .inr (.inr (.inr (.inr ⟨_, hb, BitFold.start_in (by show 0 < 24 * (64 * 2 ^ j); omega)⟩)))
  refine free_go hx hp hA ((O.regs .r13 rfl).trans hr13) (by have := O.regs .r14 rfl; show NativeRustcX64.Sym.low .W8 (s'.data.regs.get64 .r14) = 0; rw [this]; exact hr14)
    (fun b hb ↦ ?_) fun s1 h1' ↦ go_run ((store_go hx hp hs ht hd0 h1').monoR fun s2 h2 ↦ .inr (next T N s2 h2))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact fun e ↦ hN.off V (by rw [← show N = V from congrArg Prod.fst e]; exact BitFold.start_in hN.pos) (inV (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact fun e ↦ hT.off V (by rw [← show T = V from congrArg Prod.fst e]; exact BitFold.start_in hT.pos) (inV List.mem_cons_self)

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFolds
