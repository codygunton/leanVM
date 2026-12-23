module

public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Kit
public import ProverAsm.Runtime.X64.Reserve
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Model

/-!
# `heap_base::<Segment>` (x86-64): the return

A walk from a body state that ends at the `ret` (`Stop.ret (load 0 80 8)`) with RSP past the
return address, the pushed registers popped from the frame and writes only in the result
(`retOk`, checked on each leaf's state in `Walks`) returns from the call (`Body.ret`): back at the
entry's return address, RSP 8 above the entry's, `SegCallPost` of the body's machine.

`Res c m' r`: `HeapBaseSpec`'s postcondition for the result `r` of the model's `heap_base`;
`Goal c`: the call's end, a return with `Res` of `heapBaseS` or a stop. `Goal.spec` turns it into
the contract's postcondition without unfolding `heapBaseS` (its result generalized).
`Body0.retOk`, `Body0.retErr`: a return writing `Ok b` or a fault's tag.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

@[expose] public section

/-- **`HeapBaseSpec`'s postcondition for the model's result `r`**: `Ok (b, s')` the machine `s'`
and `Ok b` at the result; an error some machine of the entry's rows and own ranges and a fault's tag. -/
def Res [Kraken.Labels] (c : Ctx) (m' : MachineData) : Except ProverAsm.Model.Execute.Fault
    (Nat × SegMem GPow) → Prop
  | .ok (b, s') => SegCallPost c.rt c.S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb s'
      (InRange c.out faultBytes) (fun _ m' ↦
        WordAt m'.dmem c.out 4 (2 ^ 32 - 1) ∧ WordAt m'.dmem (c.out + 4#64) 4 b) c.m0 m'
  | .error _ => ∃ s' : SegMem GPow, s'.seg.rows = c.s.seg.rows ∧ s'.seg.own = c.s.seg.own ∧
      SegCallPost c.rt c.S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb s'
        (InRange c.out faultBytes) (fun _ m' ↦ ∃ t, WordAt m'.dmem c.out 4 t ∧ (t = 2 ∨ t = 3))
        c.m0 m'

/-- **The call's end**: back at the entry's return address, RSP 8 above, `Res` of the model's
`heap_base`; or a stop. -/
def Goal [Host] (c : Ctx) (st : MachineState) : Prop :=
  (st.pc = retOf c.m0 ∧ rspOf st.data = c.R + 8#64 ∧
    Res c st.data (ProverAsm.Model.Execute.heapBaseS (M := SegMem GPow) c.cell c.s)) ∨ AtStop st

end

public section

variable [Kraken.Labels] {c : Ctx} {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
  {tb1 : Option GPowHdr} {st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
  {rt0 : BitVec 64}

omit [Kraken.Labels] in
theorem retOk_iff {S : SState} : retOk S = true ↔
    S.reg .rsp = some (.ptr 0 88) ∧ S.reg .rbx = some (.load 0 32 8) ∧
    S.reg .r12 = some (.load 0 40 8) ∧ S.reg .r13 = some (.load 0 48 8) ∧
    S.reg .r14 = some (.load 0 56 8) ∧ S.reg .r15 = some (.load 0 64 8) ∧
    S.reg .rbp = some (.load 0 72 8) ∧ ∀ w ∈ S.mem, w.r = 2 ∧ w.off + w.n ≤ 72 := by
  simp only [retOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
  tauto

/-- A pushed register's frame word, `F + (80 - y)` the entry's `R - y`. -/
theorem Ctx.Pre.push_addr (P : c.Pre) {y : Nat} (hy : y ≤ 80) :
    c.F + BitVec.ofNat 64 (80 - y) = c.R - BitVec.ofNat 64 y := by
  apply BitVec.eq_of_toNat_eq
  have hF := P.F_toNat
  have := P.T80'
  have htop := P.top
  rw [toNat_add_of_lt (by rw [hF]; omega), hF, P.sub_toNat hy]
  omega

/-- **The return**: from a body state, a leaf of `retOk`'s shape at the `ret`, its writes in the
result, is back at the entry's return address with RSP 8 above the entry's, `SegCallPost` of the
body's machine. -/
theorem Body0.ret (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 st) {S' : SState} {st' : MachineState}
    (hwf : (henv c.F c.sa c.out st rs ro (fun _ ↦ 0) rt0).WFRo)
    (hm : Match (henv c.F c.sa c.out st rs ro (fun _ ↦ 0) rt0) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.load 0 80 8).eval (henv c.F c.sa c.out st rs ro (fun _ ↦ 0) rt0)))
    (hok : retOk S' = true) {ret : SegHdrs → MachineData → Prop} (hret : ∀ h', ret h' st'.data) :
    st'.pc = retOf c.m0 ∧ rspOf st'.data = c.R + 8#64 ∧
      SegCallPost c.rt c.S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb s1
        (InRange c.out faultBytes) ret c.m0 st'.data := by
  obtain ⟨hrsp, hrbx, hr12, hr13, hr14, hr15, hrbp, hw⟩ := retOk_iff.1 hok
  set env := henv c.F c.sa c.out st rs ro (fun _ ↦ 0) rt0 with henv_def
  have hb0 : env.base 0 = c.F := henv_base0
  have hT := P.T80'
  have htop := P.top
  have hF := P.F_toNat
  -- A popped register is the entry's.
  have pop : ∀ y ∈ pushed, ∀ o, o = 80 - y.1 → S'.reg y.2 = some (.load 0 o 8) →
      reg st'.data y.2 = reg c.m0 y.2 := by
    intro y hy o ho hS
    have hy80 : y.1 ≤ 80 := by
      simp only [pushed, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hwd := B.saves y hy
    rw [← P.push_addr hy80, ← ho, ← hb0] at hwd
    refine (hm.regs _ _ hS).trans ?_
    show env.load 0 o 8 = _
    rw [ProverAsm.Runtime.X64.Reserve.load_wordAt hwd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsv : ∀ r, calleeSaved r = true → st'.data.regs.get64 r = c.m0.regs.get64 r := by
    intro r hr
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact pop (48, .rbx) (by simp [pushed]) 32 rfl hrbx
    · exact pop (8, .rbp) (by simp [pushed]) 72 rfl hrbp
    · exact pop (40, .r12) (by simp [pushed]) 40 rfl hr12
    · exact pop (32, .r13) (by simp [pushed]) 48 rfl hr13
    · exact pop (24, .r14) (by simp [pushed]) 56 rfl hr14
    · exact pop (16, .r15) (by simp [pushed]) 64 rfl hr15
  have hnwo : NoWrap c.out faultBytes := P.outOk.2.1
  have hsame : SameOutside st.dmem st'.data.dmem (InRange c.out faultBytes) := fun p hp ↦
    hm.get?_mem0_ro hwf fun ⟨w, hwm, b, sz, hbs, h1, h2⟩ ↦ hp (by
      obtain ⟨hr, hn⟩ := hw w hwm
      rw [hr] at hbs
      simp only [env, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hbs
      obtain ⟨rfl, rfl⟩ := hbs
      rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat hnwo]
      unfold faultBytes at *
      omega)
  refine ⟨?_, ?_, B.finish P (hm.kept_ro hwf) hsame hsv (hm.df.trans B.df) hret⟩
  · -- The return address is the entry's.
    rw [hpc]
    have hsr : ∀ j < 8, scratchRet c.m0 c.S (c.R + BitVec.ofNat 64 j) := fun j hj ↦ by
      rw [P.scratchRet_iff, toNat_add_of_lt (by omega)]
      omega
    have hget : ∀ j < 8, c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) =
        some ((c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j)).getD 0) := fun j hj ↦ by
      have := (P.stack0 (hsr j hj)).1
      revert this
      cases c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) <;> simp
    rw [retOf, loadInt_of_get? _ _ 8 _ hget, Option.getD_some]
    show Int64.ofBitVec (env.load 0 80 8) = _
    unfold Env.load
    congr 3
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    have e : env.base 0 + BitVec.ofNat 64 (80 + j) = c.R + BitVec.ofNat 64 j := by
      rw [hb0]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    show (st.dmem.get? _).getD 0 = _
    rw [e, B.retA j hj]
  · show st'.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show env.base 0 + BitVec.ofInt 64 88 = _
    rw [hb0, show BitVec.ofInt 64 88 = BitVec.ofNat 64 88 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega


/-- **A word a leaf writes**: `n` bytes of the value `v` at `o` in region `r`. -/
theorem _root_.NativeRustcX64.Sym.Match.wordAt_written {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o n : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hle : o + n ≤ sz) {v : Sym} (hw : ∀ i < n, findWrite r (o + i) S.mem = some (v, i))
    (hv : (v.eval env).toNat < 256 ^ n) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) n (v.eval env).toNat :=
  wordAt_of_digits hv fun i hi ↦ by
    have := hm.bytesAt_write hb hle hw i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this]
    unfold Sym.byteOf
    rw [Nat.pow_mul]

omit [Kraken.Labels] in
/-- The result's region in the body's environment. -/
theorem henv_out {F sa out : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (henv F sa out st rs ro vars ret).regions[2]? = some (out, 72) := rfl

/-- **The tag word a leaf writes** at the result: the literal `t`. -/
theorem tag_written {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {out : BitVec 64} (hb : env.regions[2]? = some (out, 72)) {t : Nat} (ht : t < 2 ^ 32)
    (hw : ∀ i < 4, findWrite 2 i S.mem = some (.lit t, i)) : WordAt m.dmem out 4 t := by
  have h := hm.wordAt_written (o := 0) (n := 4) hb (by decide) (fun i hi ↦ by rw [Nat.zero_add]; exact hw i hi)
    (v := .lit t) (by
      show (BitVec.ofNat 64 t).toNat < _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ht)
  rw [BitVec.add_zero] at h
  show WordAt m.dmem out 4 t
  have e : (Sym.lit t).eval env = BitVec.ofNat 64 t := rfl
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  exact h

/-- **The contract's postcondition from `Goal`'s**, `heapBaseS`'s result generalized. -/
theorem res_spec (c : Ctx) (m' : MachineData)
    (h : Res c m' (ProverAsm.Model.Execute.heapBaseS (M := SegMem GPow) c.cell c.s)) :
    let post (s' : SegMem GPow) (ret : MachineData → Prop) :=
      SegCallPost c.rt c.S c.σ (reg c.m0 .rsi) c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb s'
        (InRange (reg c.m0 .rdi) faultBytes) (fun _ ↦ ret) c.m0 m'
    match ProverAsm.Model.Execute.heapBaseS (M := SegMem GPow) (u32Arg c.m0 .rdx) c.s with
    | .ok (b, s') => post s' fun m' ↦
        WordAt m'.dmem (reg c.m0 .rdi) 4 (2 ^ 32 - 1) ∧ WordAt m'.dmem (reg c.m0 .rdi + 4#64) 4 b
    | .error _ => ∃ s', s'.seg.rows = c.s.seg.rows ∧ s'.seg.own = c.s.seg.own ∧
        post s' fun m' ↦ ∃ t, WordAt m'.dmem (reg c.m0 .rdi) 4 t ∧ (t = 2 ∨ t = 3) := by
  revert h
  show Res c m' (ProverAsm.Model.Execute.heapBaseS (M := SegMem GPow) c.cell c.s) → _
  generalize ProverAsm.Model.Execute.heapBaseS (M := SegMem GPow) c.cell c.s = r
  rcases r with f | ⟨b, s'⟩ <;> exact id

end

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
