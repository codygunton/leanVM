module

public import ProverX64V3Clmul.KeccakGkr.Skip.AddMulExec
public import ProverX64V3Clmul.KeccakGkr.Skip.Cofactor
public import ProverX64V3Clmul.Pool.GPowers.Ends
public import ProverX64V3Clmul.Pool.GPowers.Seed
import ProverX64V3Clmul.Runtime.DfWalk

/-!
# `skip_sums`' reductions (x86-64)

After `SkipBlock::run`, each task adds `get(slot(half, i))` times the group's weight
`groups[2 row + half]` into total `i` (`add_mul`, `prover.rs:383`), for `half < 2` and the 65
totals: the loops `b129`/`b130` (`half = 0`, slot `i < 64 ? i : 128`) and `b132`/`b133`
(`half = 1`, slot `i < 64 ? 64 + i : 129`). `b129` and `b132` check the group's index against
`groups.len()`; `b130` and `b133` are one total each (`AddMulExec.lean`).

- `red0_iter`, `red1_iter`: one total of each loop.
- `red0_loop`, `red1_loop`: each loop over the 65 totals.
- `reduce_task`: a task's reductions, `b127` to the next task's `b44` (or the return, `b135`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Runtime (WordAt wordOf AtStop stopEntries)
open ProverX64V3Clmul.Pool (load_eq_wordOf exec_at_ro pc_cond_false pc_cond_true)
open ProverX64V3Clmul.Pool.GPowers (wordAt_of_bytesAt ofNat_wordOf)

@[expose] public section

/-- Slot `s`'s sums of `sb` in the box at `box`: word `j` of `acc s k` at `128 s + 32 k + 8 j`. -/
def AccAt (d : DataMem) (box : BitVec 64) (sb : SkipBlock) : Prop :=
  ∀ s < 130, ∀ k < 4, ∀ j : Fin 4,
    WordAt d (box + BitVec.ofNat 64 (128 * s + 32 * k + 8 * j)) 8 (sb.acc s k j).toNat

/-- Total `i`'s seven words `tot` at `buf + 56 i`. -/
def TotAt (d : DataMem) (buf : BitVec 64) (i : Nat) (tot : ℕ → BitVec 64) : Prop :=
  ∀ t < 7, WordAt d (buf + BitVec.ofNat 64 (56 * i + 8 * t)) 8 (tot t).toNat

/-- **What a reduction reads** in `m`: the box's sums (`AccAt`), `groups`' header at `gv` (its
buffer `gp` and a length above the group's index `n`), the group's weight `gw` at `gp + 24 n`, the
stack's 40 bytes at RSP; the totals' 3640 bytes at `buf`, apart from all of them. -/
structure RedIn (m : MachineData) (sb : SkipBlock) (box buf gv gp : BitVec 64) (n : Nat)
    (gw : ℕ → BitVec 64) : Prop where
  acc : AccAt m.dmem box sb
  gvp : WordAt m.dmem (gv + 8#64) 8 gp.toNat
  gvn : ∃ nG, WordAt m.dmem (gv + 16#64) 8 nG ∧ n < nG
  grp : ∀ k < 3, WordAt m.dmem (gp + BitVec.ofNat 64 (24 * n + 8 * k)) 8 (gw k).toNat
  boxMap : Mapped m.dmem box 16640
  boxNw : NoWrap box 16640
  bufMap : Mapped m.dmem buf 3640
  bufNw : NoWrap buf 3640
  gvMap : Mapped m.dmem gv 24
  gvNw : NoWrap gv 24
  gMap : Mapped m.dmem (gp + BitVec.ofNat 64 (24 * n)) 24
  gNw : NoWrap (gp + BitVec.ofNat 64 (24 * n)) 24
  stkMap : Mapped m.dmem (reg m .rsp) 40
  stkNw : NoWrap (reg m .rsp) 40
  apBox : Apart buf 3640 box 16640
  apStk : Apart buf 3640 (reg m .rsp) 40
  apGv : Apart buf 3640 gv 24
  apG : Apart buf 3640 (gp + BitVec.ofNat 64 (24 * n)) 24
  stkBox : Apart (reg m .rsp) 40 box 16640
  stkGv : Apart (reg m .rsp) 40 gv 24
  stkG : Apart (reg m .rsp) 40 (gp + BitVec.ofNat 64 (24 * n)) 24

end

public section

variable [Host] {k : Nat}

omit [Host] in
/-- A byte of a range apart from `[c, c + L)` is outside it. -/
theorem not_inRange_of_apart {c b : BitVec 64} {L l j : Nat} (hc : NoWrap c L) (hb : NoWrap b l)
    (hap : Apart c L b l) (hj : j < l) : ¬ InRange c L (b + BitVec.ofNat 64 j) := by
  unfold NoWrap at hc hb
  unfold Apart at hap
  unfold InRange
  rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] in
/-- `a + y` is in the `n` bytes at `a`. -/
theorem inRange_ofNat {a : BitVec 64} {n y : Nat} (hy : y < n) (hn : n ≤ 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 y) := by
  unfold InRange
  rw [add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hy

omit [Host] in
/-- Word `t` of total `j` is outside total `i ≠ j`. -/
theorem row_out {buf : BitVec 64} (hb : NoWrap buf 3640) {i j t x : Nat} (hi : i < 65) (hj : j < 65)
    (hij : j ≠ i) (ht : t < 7) (hx : x < 8) :
    ¬ InRange (buf + BitVec.ofNat 64 (56 * i)) 56 (buf + BitVec.ofNat 64 (56 * j + 8 * t) + BitVec.ofNat 64 x) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold NoWrap at hb
  unfold InRange
  rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  have : 56 * j + 8 * t + x < 56 * i ∨ 56 * i + 56 ≤ 56 * j + 8 * t + x := by omega
  omega

omit [Host] in
/-- Total `j`'s words where memory keeps them. -/
theorem TotAt.congr {d d' : DataMem} {buf : BitVec 64} {j : Nat} {tot : ℕ → BitVec 64}
    (h : TotAt d buf j tot)
    (hk : ∀ t < 7, ∀ x < 8, d'.get? (buf + BitVec.ofNat 64 (56 * j + 8 * t) + BitVec.ofNat 64 x) =
      d.get? (buf + BitVec.ofNat 64 (56 * j + 8 * t) + BitVec.ofNat 64 x)) :
    TotAt d' buf j tot := fun t ht ↦ wordAt_congr (hk t ht) (h t ht)

omit [Host] in
/-- What a reduction reads, in a later memory equal outside the totals and the stack, the stack as
it was and still mapped. -/
theorem RedIn.congr {m m' : MachineData} {sb : SkipBlock} {box buf gv gp : BitVec 64} {n : Nat}
    {gw : ℕ → BitVec 64} (h : RedIn m sb box buf gv gp n gw) (hrsp : reg m' .rsp = reg m .rsp)
    (hout : ∀ a, ¬ InRange buf 3640 a → ¬ InRange (reg m .rsp) 40 a → m'.dmem.get? a = m.dmem.get? a)
    (hmap : Mapped m'.dmem buf 3640) (hsmap : Mapped m'.dmem (reg m .rsp) 40) :
    RedIn m' sb box buf gv gp n gw := by
  have hk : ∀ {b : BitVec 64} {l : Nat}, NoWrap b l → Apart buf 3640 b l →
      Apart (reg m .rsp) 40 b l → ∀ x < l,
      m'.dmem.get? (b + BitVec.ofNat 64 x) = m.dmem.get? (b + BitVec.ofNat 64 x) :=
    fun hb hap hap' x hx ↦ hout _ (not_inRange_of_apart h.bufNw hb hap hx)
      (not_inRange_of_apart h.stkNw hb hap' hx)
  have hB := hk h.boxNw h.apBox h.stkBox
  have hV := hk h.gvNw h.apGv h.stkGv
  have hG := hk h.gNw h.apG h.stkG
  -- A word inside a region apart from the totals and the stack.
  have hw : ∀ {b : BitVec 64} {l o x : Nat}, (∀ y < l, m'.dmem.get? (b + BitVec.ofNat 64 y) =
      m.dmem.get? (b + BitVec.ofNat 64 y)) → o + 8 ≤ l →
      WordAt m.dmem (b + BitVec.ofNat 64 o) 8 x → WordAt m'.dmem (b + BitVec.ofNat 64 o) 8 x :=
    fun hr ho hx ↦ wordAt_congr (fun y hy ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hr _ (by omega)) hx
  obtain ⟨nG, hnG, hlt⟩ := h.gvn
  refine ⟨fun s hs k hk j ↦ hw hB (by have := j.isLt; omega) (h.acc s hs k hk j), ?_,
    ⟨nG, ?_, hlt⟩, fun k hk ↦ ?_, mapped_congr hB h.boxMap, h.boxNw, hmap, h.bufNw,
    mapped_congr hV h.gvMap, h.gvNw, mapped_congr hG h.gMap, h.gNw, by rw [hrsp]; exact hsmap,
    by rw [hrsp]; exact h.stkNw, h.apBox, by rw [hrsp]; exact h.apStk, h.apGv, h.apG,
    by rw [hrsp]; exact h.stkBox, by rw [hrsp]; exact h.stkGv, by rw [hrsp]; exact h.stkG⟩
  · exact hw hV (by omega) h.gvp
  · exact hw hV (by omega) hnG
  · have := hw hG (o := 8 * k) (by omega)
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h.grp k hk)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this

omit [Host] in
/-- Every total's words: the totals' 3640 bytes are mapped. -/
theorem mapped_of_totAt {d : DataMem} {buf : BitVec 64} {f : ℕ → ℕ → BitVec 64}
    (h : ∀ i < 65, TotAt d buf i (f i)) : Mapped d buf 3640 := by
  intro x hx
  have := (h (x / 56) (by omega) (x % 56 / 8) (by omega)).1 (x % 8) (by omega)
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add,
    show 56 * (x / 56) + 8 * (x % 56 / 8) + x % 8 = x by omega] at this

omit [Host] in
/-- The stack's environment: its 512 bytes at RSP, read-only. -/
abbrev stkEnv (m : MachineData) : Env :=
  { Env.ofMachine m [(reg m .rsp, 512)] with roRegions := [0] }

omit [Host] in
theorem stkEnv_wf {m : MachineData} (hm : Mapped m.dmem (reg m .rsp) 512)
    (hnw : NoWrap (reg m .rsp) 512) : (stkEnv m).WFRo := by
  refine Env.wf_of_ro ⟨⟨hm, hnw⟩, trivial⟩ ?_
  intro r r' _ _ _ _ hr _ h1 _
  have : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
  exact absurd (by simp only [List.mem_cons, List.not_mem_nil]; omega) hr

omit [Host] in
theorem stkEnv_match [Kraken.Labels] (m : MachineData) : Match (stkEnv m) stkS m :=
  match_ofMachine_ro ⟨rfl, trivial⟩ ⟨by show reg m .rsp = reg m .rsp + BitVec.ofInt 64 0; simp, trivial⟩
    trivial trivial trivial

omit [Host] in
/-- After a run from `stkS` that stores nothing: memory as it was, and each register the run keeps. -/
theorem stk_after [Kraken.Labels] {m : MachineData} {S' : SState} {d : MachineData} (hwf : (stkEnv m).WFRo)
    (hm : Match (stkEnv m) S' d) (hmem : S'.mem = []) :
    (∀ a, d.dmem.get? a = m.dmem.get? a) ∧
    ∀ r, S'.reg r = some ((stkS.reg r).getD (.reg r)) → reg d r = reg m r := by
  constructor
  · intro a
    refine hm.get?_mem0_ro hwf ?_
    rintro ⟨w, hw, -⟩
    rw [hmem] at hw
    cases hw
  intro r hr
  have h := hm.regs r _ hr
  by_cases hs : r = .rsp
  · subst hs
    rw [stkS_reg.1] at h
    refine h.trans ?_
    show (stkEnv m).base 0 + BitVec.ofInt 64 0 = _
    simp [Env.base, Env.ofMachine]
  · rw [stkS_reg.2 r (mem_allRegs r) hs] at h
    exact h

theorem b129_at (hp : Placed code k) : b129.IsInfixAt Host.prog (k + b129Offset) :=
  b129_in_code.trans hp.1 (by decide)

theorem b130_at (hp : Placed code k) : b130.IsInfixAt Host.prog (k + b130Offset) :=
  b130_in_code.trans hp.1 (by decide)

omit [Host] in
/-- A word in an environment's region, from a `WordAt` there. -/
theorem load_of_wordAt [Kraken.Labels] {env : Env} {r : Nat} {b : BitVec 64} {l o : Nat}
    {x : BitVec 64} (hb : env.regions[r]? = some (b, l))
    (hw : WordAt env.mem0 (b + BitVec.ofNat 64 o) 8 x.toNat) : env.load r o 8 = x := by
  have hbase : env.base r = b := by simp [Env.base, hb]
  rw [load_eq_wordOf, hbase, hw.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Host] in
/-- A sub-range is mapped. -/
theorem mapped_sub {d : DataMem} {a : BitVec 64} {n o l : Nat} (h : Mapped d a n) (hl : o + l ≤ n) :
    Mapped d (a + BitVec.ofNat 64 o) l := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h (o + i) (by omega)

omit [Host] in
theorem noWrap_sub {a : BitVec 64} {n o l : Nat} (h : NoWrap a n) (hl : o + l ≤ n) (hl0 : 0 < l) :
    NoWrap (a + BitVec.ofNat 64 o) l := by
  unfold NoWrap at h ⊢; rw [toNat_add_ofNat _ _ (by omega)]; omega

omit [Host] in
/-- Sub-ranges of apart ranges are apart. -/
theorem apart_sub {a b : BitVec 64} {n m o l o' l' : Nat} (h : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hl : o + l ≤ n) (hl' : o' + l' ≤ m) (h0 : 0 < l) (h0' : 0 < l') :
    Apart (a + BitVec.ofNat 64 o) l (b + BitVec.ofNat 64 o') l' := by
  unfold Apart NoWrap at *
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega

omit [Host] in
/-- `b130`'s slot: RDI's total `i`, slot `slot 0 i`, times `128`. -/
theorem slot0S_eval [Kraken.Labels] {env : Env} {i : Nat} (hi : i < 65)
    (h : env.regs .rdi = BitVec.ofNat 64 i) : slot0S.eval env = BitVec.ofNat 64 (128 * slot 0 i) := by
  simp only [slot0S, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, h]
  have hc : (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 64) = decide (i < 64) := by
    simp [BitVec.ult]; omega
  by_cases h64 : i < 64
  · simp [hc, slot, h64, shiftCount, shiftMask, ext, low, Width.bits]
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
  · simp [hc, slot, h64, shiftCount, shiftMask, ext, low, Width.bits]

omit [Host] in
/-- `b133`'s slot: RDX's total `i`, slot `slot 1 i`, times `128`. -/
theorem slot1S_eval [Kraken.Labels] {env : Env} {i : Nat} (hi : i < 65)
    (h : env.regs .rdx = BitVec.ofNat 64 i) : slot1S.eval env = BitVec.ofNat 64 (128 * slot 1 i) := by
  simp only [slot1S, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, h]
  have hc : (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 64) = decide (i < 64) := by
    simp [BitVec.ult]; omega
  by_cases h64 : i < 64
  · simp [hc, slot, h64, shiftCount, shiftMask, ext, low, Width.bits]
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
  · simp [hc, slot, h64, shiftCount, shiftMask, ext, low, Width.bits]

theorem b132_at (hp : Placed code k) : b132.IsInfixAt Host.prog (k + b132Offset) :=
  b132_in_code.trans hp.1 (by decide)

theorem b133_at (hp : Placed code k) : b133.IsInfixAt Host.prog (k + b133Offset) :=
  b133_in_code.trans hp.1 (by decide)

theorem label_152_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_152" = Host.addrOf (k + b132Offset) :=
  hp.label (j := b132Offset) (by decide +kernel)

theorem b127_at (hp : Placed code k) : b127.IsInfixAt Host.prog (k + b127Offset) :=
  b127_in_code.trans hp.1 (by decide)
theorem b128_at (hp : Placed code k) : b128.IsInfixAt Host.prog (k + b128Offset) :=
  b128_in_code.trans hp.1 (by decide)
theorem b131_at (hp : Placed code k) : b131.IsInfixAt Host.prog (k + b131Offset) :=
  b131_in_code.trans hp.1 (by decide)
theorem b134_at (hp : Placed code k) : b134.IsInfixAt Host.prog (k + b134Offset) :=
  b134_in_code.trans hp.1 (by decide)

theorem label_46_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_46" = Host.addrOf (k + b44Offset) :=
  hp.label (j := b44Offset) (by decide +kernel)

theorem label_56_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_56" = Host.addrOf (k + b129Offset) :=
  hp.label (j := b129Offset) (by decide +kernel)

/-- **One total of the first reduction**: from `b129` at total `i` (RDI), the totals' cursor RDX at
`buf + 56 i` and their end R13 at `buf + 56 · 65`, the group's index `n` in RAX and `&groups` at
`RSP + 32`, the machine reaches `b129` again (or `b131` after the last total) with RDI and RDX one
total on, total `i` `add_mul` of slot `slot 0 i`'s `get` and the group's weight, every other byte
kept. -/
theorem red0_iter (hp : Placed code k) {sb : SkipBlock} {box buf gv gp : BitVec 64} {n : Nat}
    {gw tot : ℕ → BitVec 64} {i : Nat} (hi : i < 65) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + b129Offset)) (hin : RedIn st.data sb box buf gv gp n gw)
    (hr15 : reg st.data .r15 = box) (hrax : reg st.data .rax = BitVec.ofNat 64 n)
    (hstk : WordAt st.data.dmem (reg st.data .rsp + 32#64) 8 gv.toNat)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 i) (hrdx : reg st.data .rdx = buf + BitVec.ofNat 64 (56 * i))
    (hr13 : reg st.data .r13 = buf + BitVec.ofNat 64 (56 * 65)) (htot : TotAt st.data.dmem buf i tot) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.data.df = st.data.df ∧
      st'.pc = (if i + 1 = 65 then Host.addrOf (k + b131Offset) else Host.addrOf (k + b129Offset)) ∧
      reg st'.data .rdi = BitVec.ofNat 64 (i + 1) ∧
      reg st'.data .rdx = buf + BitVec.ofNat 64 (56 * (i + 1)) ∧
      (∀ r ∈ [Reg64.rax, .rsp, .rbp, .r13, .r15], reg st'.data r = reg st.data r) ∧
      TotAt st'.data.dmem buf i (addMul 4 3 tot (getW sb (slot 0 i)) gw) ∧
      ∀ a, ¬ InRange (buf + BitVec.ofNat 64 (56 * i)) 56 a → st'.data.dmem.get? a = st.data.dmem.get? a)
      st := by
  set m := st.data with hm
  obtain ⟨nG, hnG, hnlt⟩ := hin.gvn
  have hnG64 : nG < 2 ^ 64 := hnG.2 ▸ ProverX64V3Clmul.Pool.GPowers.wordOf_lt _ _ 8
  -- The bound check, `b129`.
  let env1 : Env := { Env.ofMachine m [(reg m .rsp, 40), (gv, 24)] with roRegions := [0, 1] }
  have hwf1 : env1.WFRo := by
    refine Env.wf_of_ro ⟨⟨hin.stkMap, hin.stkNw⟩, ⟨hin.gvMap, hin.gvNw⟩, trivial⟩ ?_
    intro r r' _ _ _ _ hr _ h1 _
    have : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (by simp only [env1, List.mem_cons, List.not_mem_nil]; omega) hr
  have hm1 : Match env1 chk0S m := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg m .rsp = reg m .rsp + BitVec.ofInt 64 0
      simp
    · show env1.load 0 32 8 = gv + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
      exact load_of_wordAt (env := env1) rfl hstk
  obtain ⟨hx1, hmem1, hregs1⟩ := chk0_out
  refine exec_at_ro (b129_at hp) chk0.run hwf1 (fun _ h ↦ by rw [hx1] at h; cases h) hpc hm1
    fun st1 hm1' hpc1 ↦ ?_
  -- It falls through: the group's index is below `groups.len()`.
  have hpc1 : st1.pc = Host.addrOf (k + b130Offset) := by
    rw [hx1] at hpc1
    refine (pc_cond_false hpc1 ?_).trans (by rw [Nat.add_assoc, b129_next])
    have hl : env1.load 1 16 8 = BitVec.ofNat 64 nG := by
      rw [load_of_wordAt (env := env1) (x := BitVec.ofNat 64 nG) rfl
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnG64]; exact hnG)]
    have hr : env1.regs .rax = BitVec.ofNat 64 n := hrax
    simp only [SBool.eval, CmpOp.apply, Sym.eval, hl, hr, low_W64]
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnG64,
      Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), hnlt, decide_true, Bool.not_true]
  -- Memory and the registers but RSI as they were.
  have hmem1 : ∀ a, st1.data.dmem.get? a = m.dmem.get? a := fun a ↦
    hm1'.get?_mem0_ro hwf1 fun ⟨w, hw, _⟩ ↦ by rw [hmem1] at hw; cases hw
  have hreg1 : ∀ r, r ≠ .rsi → reg st1.data r = reg m r := by
    intro r hr
    have h := hm1'.regs r _ (hregs1 r (mem_allRegs r) hr)
    by_cases hs : r = .rsp
    · subst hs
      rw [chk0S_reg.1] at h
      refine h.trans ?_
      show env1.base 0 + BitVec.ofInt 64 0 = _
      simp [Env.base, env1, Env.ofMachine]
    · rw [chk0S_reg.2 r (mem_allRegs r) hs] at h
      exact h
  -- The total, `b130`, on slot `slot 0 i`.
  set s := slot 0 i with hs
  have hs130 : s < 130 := slot_lt (by omega) hi
  have hrsp1 := hreg1 .rsp (by decide)
  set d1 := st1.data with hd1
  have hw1 : ∀ {a : BitVec 64} {l x : Nat}, WordAt m.dmem a l x → WordAt d1.dmem a l x :=
    fun h ↦ wordAt_congr (fun i _ ↦ hmem1 _) h
  have hmap1 : ∀ {a : BitVec 64} {l : Nat}, Mapped m.dmem a l → Mapped d1.dmem a l :=
    fun h ↦ mapped_congr (fun i _ ↦ hmem1 _) h
  let gb := gp + BitVec.ofNat 64 (24 * n)
  let tb := buf + BitVec.ofNat 64 (56 * i)
  let ab := box + BitVec.ofNat 64 (128 * s)
  let env2 : Env := { Env.ofMachine d1 [(ab, 128), (reg m .rsp, 40), (gv, 24), (gb, 24), (tb, 56)]
    with roRegions := [0, 1, 2, 3] }
  have hab : 128 * s + 128 ≤ 16640 := by omega
  have htb : 56 * i + 56 ≤ 3640 := by omega
  have hwf2 : env2.WFRo := by
    refine Env.wf_of_ro ⟨⟨hmap1 (mapped_sub hin.boxMap hab), noWrap_sub hin.boxNw hab (by omega)⟩,
      ⟨hmap1 hin.stkMap, hin.stkNw⟩, ⟨hmap1 hin.gvMap, hin.gvNw⟩, ⟨hmap1 hin.gMap, hin.gNw⟩,
      ⟨hmap1 (mapped_sub hin.bufMap htb), noWrap_sub hin.bufNw htb (by omega)⟩, trivial⟩ ?_
    intro r r' b b' l l' hr hne h1 h2
    have hr5 : r < 5 := (List.getElem?_eq_some_iff.mp h1).1
    have hr4 : r = 4 := by simp only [env2, List.mem_cons, List.not_mem_nil] at hr; omega
    subst hr4
    simp only [env2, Env.ofMachine] at h1 h2
    obtain ⟨rfl, rfl⟩ := Option.some.inj h1 |> Prod.mk.inj
    have hr5' : r' < 5 := (List.getElem?_eq_some_iff.mp h2).1
    interval_cases r'
    · obtain ⟨rfl, rfl⟩ := Option.some.inj h2 |> Prod.mk.inj
      exact apart_sub hin.apBox hin.bufNw hin.boxNw htb hab (by omega) (by omega)
    · obtain ⟨rfl, rfl⟩ := Option.some.inj h2 |> Prod.mk.inj
      have := apart_sub hin.apStk hin.bufNw hin.stkNw htb (o' := 0) (l' := 40) (by omega) (by omega) (by omega)
      rwa [BitVec.add_zero] at this
    · obtain ⟨rfl, rfl⟩ := Option.some.inj h2 |> Prod.mk.inj
      have := apart_sub hin.apGv hin.bufNw hin.gvNw htb (o' := 0) (l' := 24) (by omega) (by omega) (by omega)
      rwa [BitVec.add_zero] at this
    · obtain ⟨rfl, rfl⟩ := Option.some.inj h2 |> Prod.mk.inj
      have := apart_sub hin.apG hin.bufNw hin.gNw htb (o' := 0) (l' := 24) (by omega) (by omega) (by omega)
      rwa [BitVec.add_zero] at this
    · exact absurd rfl hne
  have hz : BitVec.ofInt 64 0 = 0#64 := by decide
  have hm2 : Match env2 red0S d1 := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, ?_, trivial⟩
    · show reg d1 .rsp = reg m .rsp + BitVec.ofInt 64 0
      rw [hz, BitVec.add_zero, hrsp1]
    · show acc0S.eval env2 = ab + BitVec.ofInt 64 0
      rw [hz, BitVec.add_zero, acc0S, eval_mkAdd64, eval_mkBin,
        slot0S_eval hi (show reg d1 .rdi = _ from (hreg1 .rdi (by decide)).trans hrdi)]
      show reg d1 .r15 + BinOp.apply .mul .W64 _ (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.mul_one, hreg1 .r15 (by decide), hr15]
      rfl
    · show env2.load 1 32 8 = gv + BitVec.ofInt 64 0
      rw [hz, BitVec.add_zero]
      exact load_of_wordAt (env := env2) rfl (hw1 hstk)
    · show grp0S.eval env2 = gb + BitVec.ofInt 64 0
      have hgp : env2.load 2 8 8 = gp := load_of_wordAt (env := env2) rfl (hw1 hin.gvp)
      have hr : env2.regs .rax = BitVec.ofNat 64 n := (hreg1 .rax (by decide)).trans hrax
      rw [hz, BitVec.add_zero, grp0S, eval_mkAdd64, eval_mkBin]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hgp, hr, gb]
      bv_omega
    · show reg d1 .rdx = tb + BitVec.ofInt 64 0
      rw [hz, BitVec.add_zero, hreg1 .rdx (by decide), hrdx]
  -- What the run reads: the slot's sums, the group's weight, the total.
  have hld : ∀ kk < 4, ∀ j : Fin 4, env2.load 0 (32 * kk + 8 * j) 8 = sb.acc s kk j := by
    intro kk hk j
    refine load_of_wordAt (env := env2) rfl ?_
    have := hw1 (hin.acc s hs130 kk hk j)
    rwa [show box + BitVec.ofNat 64 (128 * s + 32 * kk + 8 * j) =
      ab + BitVec.ofNat 64 (32 * kk + 8 * j) by
        simp only [ab]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]] at this
  have hgw : ∀ kk < 3, env2.load 3 (8 * kk) 8 = gw kk := by
    intro kk hk
    refine load_of_wordAt (env := env2) rfl ?_
    have := hw1 (hin.grp kk hk)
    rwa [show gp + BitVec.ofNat 64 (24 * n + 8 * kk) = gb + BitVec.ofNat 64 (8 * kk) by
      simp only [gb]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at this
  have htt : ∀ t < 7, env2.load 4 (8 * t) 8 = tot t := by
    intro t ht
    refine load_of_wordAt (env := env2) rfl ?_
    have := hw1 (htot t ht)
    rwa [show buf + BitVec.ofNat 64 (56 * i + 8 * t) = tb + BitVec.ofNat 64 (8 * t) by
      simp only [tb]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at this
  have hrdx2' : env2.regs .rdx = tb := (hreg1 .rdx (by decide)).trans hrdx
  have hr132 : env2.regs .r13 = buf + BitVec.ofNat 64 (56 * 65) := (hreg1 .r13 (by decide)).trans hr13
  -- The run.
  obtain ⟨hx2, hmem2, hrdi2, hrdx2, -, hkeep2⟩ := red0_out
  refine exec_at_ro (b130_at hp) red0.run hwf2 (fun _ h ↦ by rw [hx2] at h; cases h) hpc1 hm2
    fun st2 hm2' hpc2 ↦ .done _ ⟨(ProverX64V3Clmul.Runtime.df_of_match hm2 hm2').trans
      (ProverX64V3Clmul.Runtime.df_of_match hm1 hm1'), ?_, ?_, ?_, fun r hr ↦ ?_, fun t ht ↦ ?_, fun a ha ↦ ?_⟩
  -- Back to `b129`, or on to `b131` after the last total.
  · rw [hx2] at hpc2
    have hbnw := hin.bufNw
    unfold NoWrap at hbnw
    have hc : (BitVec.ofNat 64 56 + tb == buf + BitVec.ofNat 64 (56 * 65)) = decide (i + 1 = 65) := by
      have e1 : BitVec.ofNat 64 56 + tb = buf + BitVec.ofNat 64 (56 * (i + 1)) := by
        simp only [tb]
        rw [show 56 * (i + 1) = 56 * i + 56 by ring, BitVec.ofNat_add]
        ac_rfl
      rw [e1]
      by_cases h65 : i + 1 = 65
      · simp only [h65, decide_true, beq_iff_eq]
      · simp only [h65, decide_false, beq_eq_false_iff_ne, ne_eq]
        intro h
        have := congrArg BitVec.toNat (add_left_cancel h)
        simp only [BitVec.toNat_ofNat] at this
        omega
    by_cases h65 : i + 1 = 65
    · simp only [h65, ↓reduceIte]
      refine (pc_cond_false hpc2 ?_).trans (by rw [Nat.add_assoc, b130_next])
      simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hrdx2', hr132]
      rw [hc]; simp [h65]
    · simp only [h65, ↓reduceIte]; rw [← label_56_eq hp]
      refine pc_cond_true hpc2 ?_
      simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hrdx2', hr132]
      rw [hc]; simp [h65]
  -- RDI and RDX one total on.
  · rw [NativeRustcX64.reg, hm2'.regs .rdi _ hrdi2]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show env2.regs .rdi = BitVec.ofNat 64 i from (hreg1 .rdi (by decide)).trans hrdi,
      BitVec.ofNat_add]
  · rw [NativeRustcX64.reg, hm2'.regs .rdx _ hrdx2]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hrdx2', tb]
    rw [show 56 * (i + 1) = 56 * i + 56 by ring, BitVec.ofNat_add]
    ac_rfl
  -- The kept registers.
  · have h := hm2'.regs r _ (hkeep2 r hr)
    by_cases hs : r = .rsp
    · subst hs
      rw [red0S_reg.1] at h
      refine h.trans ?_
      show env2.base 1 + BitVec.ofInt 64 0 = _
      simp [Env.base, env2, Env.ofMachine, m]
    · rw [red0S_reg.2 r (mem_allRegs r) hs] at h
      exact h.trans (hreg1 r (by rintro rfl; simp at hr))
  -- Total `i`: `add_mul`.
  · have hb := hm2'.bytesAt_write (r := 4) (o := 8 * t) (n := 8) rfl (by omega)
      (fun j hj ↦ by rw [hmem2]; exact amMem_find t ht j hj)
    rw [amWords_get (env := env2) sb s hld hgw htt t ht] at hb
    have := wordAt_of_bytesAt hb
    rwa [show tb + BitVec.ofNat 64 (8 * t) = buf + BitVec.ofNat 64 (56 * i + 8 * t) by
      simp only [tb]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at this
  -- Every other byte kept.
  · rw [hm2'.get?_mem0_ro hwf2 ?_]
    · exact hmem1 a
    rintro ⟨w, hw, b, sz, hb, h1, h2⟩
    rw [hmem2] at hw
    obtain ⟨hr4, hle⟩ := amMem_written w hw
    rw [hr4] at hb
    simp only [env2, Env.ofMachine] at hb
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
    have hbnw := hin.bufNw
    unfold NoWrap at hbnw
    have htbn : (buf + BitVec.ofNat 64 (56 * i)).toNat = buf.toNat + 56 * i :=
      toNat_add_ofNat _ _ (by omega)
    have htbn' : tb.toNat = buf.toNat + 56 * i := htbn
    refine ha ?_
    unfold InRange
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
    omega

/-- **One total of the second reduction**: from `b132` at total `i` (RDX), the totals' cursor at
`RSP + 16` on `buf + 56 i` and their end R13 at `buf + 56 · 65`, the group's index `n` in R12 and
`&groups` in RAX, the machine reaches `b132` again (or `b134` after the last total) with RDX and
the cursor one total on, total `i` `add_mul` of slot `slot 1 i`'s `get` and the group's weight,
every other byte kept. -/
theorem red1_iter (hp : Placed code k) {sb : SkipBlock} {box buf gv gp : BitVec 64} {n : Nat}
    {gw tot : ℕ → BitVec 64} {i : Nat} (hi : i < 65) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + b132Offset)) (hin : RedIn st.data sb box buf gv gp n gw)
    (hr15 : reg st.data .r15 = box) (hr12 : reg st.data .r12 = BitVec.ofNat 64 n)
    (hrax : reg st.data .rax = gv)
    (hrdx : reg st.data .rdx = BitVec.ofNat 64 i)
    (hcur : WordAt st.data.dmem (reg st.data .rsp + 16#64) 8 (buf + BitVec.ofNat 64 (56 * i)).toNat)
    (hr13 : reg st.data .r13 = buf + BitVec.ofNat 64 (56 * 65)) (htot : TotAt st.data.dmem buf i tot) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.data.df = st.data.df ∧
      st'.pc = (if i + 1 = 65 then Host.addrOf (k + b134Offset) else Host.addrOf (k + b132Offset)) ∧
      reg st'.data .rdx = BitVec.ofNat 64 (i + 1) ∧
      WordAt st'.data.dmem (reg st.data .rsp + 16#64) 8 (buf + BitVec.ofNat 64 (56 * (i + 1))).toNat ∧
      (∀ r ∈ [Reg64.rax, .rcx, .rsp, .rbp, .r12, .r13, .r14, .r15], reg st'.data r = reg st.data r) ∧
      TotAt st'.data.dmem buf i (addMul 4 3 tot (getW sb (slot 1 i)) gw) ∧
      ∀ a, ¬ InRange (buf + BitVec.ofNat 64 (56 * i)) 56 a → ¬ InRange (reg st.data .rsp + 16#64) 8 a →
        st'.data.dmem.get? a = st.data.dmem.get? a)
      st := by
  set m := st.data with hm
  obtain ⟨nG, hnG, hnlt⟩ := hin.gvn
  have hnG64 : nG < 2 ^ 64 := hnG.2 ▸ ProverX64V3Clmul.Pool.GPowers.wordOf_lt _ _ 8
  -- The bound check, `b129`.
  let env1 : Env := { Env.ofMachine m [(reg m .rsp, 40), (gv, 24)] with roRegions := [0, 1] }
  have hwf1 : env1.WFRo := by
    refine Env.wf_of_ro ⟨⟨hin.stkMap, hin.stkNw⟩, ⟨hin.gvMap, hin.gvNw⟩, trivial⟩ ?_
    intro r r' _ _ _ _ hr _ h1 _
    have : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (by simp only [env1, List.mem_cons, List.not_mem_nil]; omega) hr
  have hm1 : Match env1 chk1S m := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg m .rsp = reg m .rsp + BitVec.ofInt 64 0
      simp
    · show reg m .rax = gv + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero, hrax]
  obtain ⟨hx1, hmem1, hregs1⟩ := chk1_out
  refine exec_at_ro (b132_at hp) chk1.run hwf1 (fun _ h ↦ by rw [hx1] at h; cases h) hpc hm1
    fun st1 hm1' hpc1 ↦ ?_
  -- It falls through: the group's index is below `groups.len()`.
  have hpc1 : st1.pc = Host.addrOf (k + b133Offset) := by
    rw [hx1] at hpc1
    refine (pc_cond_false hpc1 ?_).trans (by rw [Nat.add_assoc, b132_next])
    have hl : env1.load 1 16 8 = BitVec.ofNat 64 nG := by
      rw [load_of_wordAt (env := env1) (x := BitVec.ofNat 64 nG) rfl
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnG64]; exact hnG)]
    have hr : env1.regs .r12 = BitVec.ofNat 64 n := hr12
    simp only [SBool.eval, CmpOp.apply, Sym.eval, hl, hr, low_W64]
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnG64,
      Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), hnlt, decide_true, Bool.not_true]
  -- Memory and the registers but RSI as they were.
  have hmem1 : ∀ a, st1.data.dmem.get? a = m.dmem.get? a := fun a ↦
    hm1'.get?_mem0_ro hwf1 fun ⟨w, hw, _⟩ ↦ by rw [hmem1] at hw; cases hw
  have hreg1 : ∀ r, r ≠ .rsi → reg st1.data r = reg m r := by
    intro r hr
    have h := hm1'.regs r _ (hregs1 r (mem_allRegs r) hr)
    by_cases hs : r = .rsp
    · subst hs
      rw [chk1S_reg.1] at h
      refine h.trans ?_
      show env1.base 0 + BitVec.ofInt 64 0 = _
      simp [Env.base, env1, Env.ofMachine]
    · rw [chk1S_reg.2 r (mem_allRegs r) hs] at h
      exact h
  -- The total, `b133`, on slot `slot 1 i`.
  set s := slot 1 i with hs
  have hs130 : s < 130 := slot_lt (by omega) hi
  have hrsp1 := hreg1 .rsp (by decide)
  set d1 := st1.data with hd1
  have hw1 : ∀ {a : BitVec 64} {l x : Nat}, WordAt m.dmem a l x → WordAt d1.dmem a l x :=
    fun h ↦ wordAt_congr (fun i _ ↦ hmem1 _) h
  have hmap1 : ∀ {a : BitVec 64} {l : Nat}, Mapped m.dmem a l → Mapped d1.dmem a l :=
    fun h ↦ mapped_congr (fun i _ ↦ hmem1 _) h
  let gb := gp + BitVec.ofNat 64 (24 * n)
  let tb := buf + BitVec.ofNat 64 (56 * i)
  let ab := box + BitVec.ofNat 64 (128 * s)
  let env2 : Env := { Env.ofMachine d1 [(ab, 128), (reg m .rsp, 24), (gv, 24), (gb, 24), (tb, 56)]
    with roRegions := [0, 2, 3] }
  have hab : 128 * s + 128 ≤ 16640 := by omega
  have htb : 56 * i + 56 ≤ 3640 := by omega
  have hstk24 : Mapped m.dmem (reg m .rsp) 24 := fun j hj ↦ hin.stkMap j (by omega)
  have hstkNw24 : NoWrap (reg m .rsp) 24 := by have := hin.stkNw; unfold NoWrap at this ⊢; omega
  have hwf2 : env2.WFRo := by
    refine Env.wf_of_ro ⟨⟨hmap1 (mapped_sub hin.boxMap hab), noWrap_sub hin.boxNw hab (by omega)⟩,
      ⟨hmap1 hstk24, hstkNw24⟩, ⟨hmap1 hin.gvMap, hin.gvNw⟩, ⟨hmap1 hin.gMap, hin.gNw⟩,
      ⟨hmap1 (mapped_sub hin.bufMap htb), noWrap_sub hin.bufNw htb (by omega)⟩, trivial⟩ ?_
    -- The stack's and the total's regions are apart from the others.
    have hS : ∀ {b : BitVec 64} {l o o' l' : Nat}, Apart (reg m .rsp) 40 b l → NoWrap b l →
        o' + l' ≤ l → 0 < l' → Apart (reg m .rsp) 24 (b + BitVec.ofNat 64 o') l' := by
      intro b l o o' l' h hb hl hl'
      have := apart_sub (o := 0) (l := 24) h hin.stkNw hb (by omega) hl (by omega) hl'
      rwa [BitVec.add_zero] at this
    have hT : ∀ {b : BitVec 64} {l o' l' : Nat}, Apart buf 3640 b l → NoWrap b l →
        o' + l' ≤ l → 0 < l' → Apart tb 56 (b + BitVec.ofNat 64 o') l' := fun h hb hl hl' ↦
      apart_sub h hin.bufNw hb htb hl (by omega) hl'
    intro r r' b b' l l' hr hne h1 h2
    have hr5 : r < 5 := (List.getElem?_eq_some_iff.mp h1).1
    have hr5' : r' < 5 := (List.getElem?_eq_some_iff.mp h2).1
    have hr14 : r = 1 ∨ r = 4 := by simp only [env2, List.mem_cons, List.not_mem_nil] at hr; omega
    simp only [env2, Env.ofMachine] at h1 h2
    rcases hr14 with rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Option.some.inj h1 |> Prod.mk.inj <;>
      interval_cases r' <;> obtain ⟨rfl, rfl⟩ := Option.some.inj h2 |> Prod.mk.inj
    · exact hS (o := 0) (l := 16640) hin.stkBox hin.boxNw hab (by omega)
    · exact absurd rfl hne
    · have h := hS (o := 0) (l := 24) (o' := 0) (l' := 24) hin.stkGv hin.gvNw (by omega) (by omega)
      rwa [BitVec.add_zero] at h
    · have h := hS (o := 0) (l := 24) (o' := 0) (l' := 24) hin.stkG hin.gNw (by omega) (by omega)
      rwa [BitVec.add_zero] at h
    · exact Or.symm (hT (l := 40) (o' := 0) (l' := 24) hin.apStk hin.stkNw (by omega) (by omega) |> fun h ↦ by
        rwa [BitVec.add_zero] at h)
    · exact hT (l := 16640) hin.apBox hin.boxNw hab (by omega)
    · exact hT (l := 40) (o' := 0) (l' := 24) hin.apStk hin.stkNw (by omega) (by omega) |> fun h ↦ by
        rwa [BitVec.add_zero] at h
    · exact hT (l := 24) (o' := 0) (l' := 24) hin.apGv hin.gvNw (by omega) (by omega) |> fun h ↦ by
        rwa [BitVec.add_zero] at h
    · exact hT (l := 24) (o' := 0) (l' := 24) hin.apG hin.gNw (by omega) (by omega) |> fun h ↦ by
        rwa [BitVec.add_zero] at h
    · exact absurd rfl hne
  have hz : BitVec.ofInt 64 0 = 0#64 := by decide
  have hcur1 : env2.load 1 16 8 = tb := load_of_wordAt (env := env2) rfl (hw1 hcur)
  have hm2 : Match env2 red1S d1 := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, ?_, trivial⟩
    · show reg d1 .rsp = reg m .rsp + BitVec.ofInt 64 0
      rw [hz, BitVec.add_zero, hrsp1]
    · show acc1S.eval env2 = ab + BitVec.ofInt 64 0
      rw [hz, BitVec.add_zero, acc1S, eval_mkAdd64, eval_mkBin,
        slot1S_eval hi (show reg d1 .rdx = _ from (hreg1 .rdx (by decide)).trans hrdx)]
      show reg d1 .r15 + BinOp.apply .mul .W64 _ (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.mul_one, hreg1 .r15 (by decide), hr15]
      rfl
    · show reg d1 .rax = gv + BitVec.ofInt 64 0
      rw [hz, BitVec.add_zero, hreg1 .rax (by decide), hrax]
    · show grp1S.eval env2 = gb + BitVec.ofInt 64 0
      have hgp : env2.load 2 8 8 = gp := load_of_wordAt (env := env2) rfl (hw1 hin.gvp)
      have hr : env2.regs .r12 = BitVec.ofNat 64 n := (hreg1 .r12 (by decide)).trans hr12
      rw [hz, BitVec.add_zero, grp1S, eval_mkAdd64, eval_mkBin]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hgp, hr, gb]
      bv_omega
    · show env2.load 1 16 8 = tb + BitVec.ofInt 64 0
      rw [hz, BitVec.add_zero, hcur1]
  -- What the run reads: the slot's sums, the group's weight, the total.
  have hld : ∀ kk < 4, ∀ j : Fin 4, env2.load 0 (32 * kk + 8 * j) 8 = sb.acc s kk j := by
    intro kk hk j
    refine load_of_wordAt (env := env2) rfl ?_
    have := hw1 (hin.acc s hs130 kk hk j)
    rwa [show box + BitVec.ofNat 64 (128 * s + 32 * kk + 8 * j) =
      ab + BitVec.ofNat 64 (32 * kk + 8 * j) by
        simp only [ab]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]] at this
  have hgw : ∀ kk < 3, env2.load 3 (8 * kk) 8 = gw kk := by
    intro kk hk
    refine load_of_wordAt (env := env2) rfl ?_
    have := hw1 (hin.grp kk hk)
    rwa [show gp + BitVec.ofNat 64 (24 * n + 8 * kk) = gb + BitVec.ofNat 64 (8 * kk) by
      simp only [gb]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at this
  have htt : ∀ t < 7, env2.load 4 (8 * t) 8 = tot t := by
    intro t ht
    refine load_of_wordAt (env := env2) rfl ?_
    have := hw1 (htot t ht)
    rwa [show buf + BitVec.ofNat 64 (56 * i + 8 * t) = tb + BitVec.ofNat 64 (8 * t) by
      simp only [tb]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at this
  have hr132 : env2.regs .r13 = buf + BitVec.ofNat 64 (56 * 65) := (hreg1 .r13 (by decide)).trans hr13
  have e1 : BitVec.ofNat 64 56 + tb = buf + BitVec.ofNat 64 (56 * (i + 1)) := by
    simp only [tb]
    rw [show 56 * (i + 1) = 56 * i + 56 by ring, BitVec.ofNat_add]
    ac_rfl
  -- The run.
  obtain ⟨hx2, hmem2, hrdx2, -, hkeep2⟩ := red1_out
  refine exec_at_ro (b133_at hp) red1.run hwf2 (fun _ h ↦ by rw [hx2] at h; cases h) hpc1 hm2
    fun st2 hm2' hpc2 ↦ .done _ ⟨(ProverX64V3Clmul.Runtime.df_of_match hm2 hm2').trans
      (ProverX64V3Clmul.Runtime.df_of_match hm1 hm1'), ?_, ?_, ?_, fun r hr ↦ ?_, fun t ht ↦ ?_, fun a ha ha' ↦ ?_⟩
  -- Back to `b132`, or on to `b134` after the last total.
  · rw [hx2] at hpc2
    have hc : (BitVec.ofNat 64 56 + tb == buf + BitVec.ofNat 64 (56 * 65)) = decide (i + 1 = 65) := by
      rw [e1]
      by_cases h65 : i + 1 = 65
      · simp only [h65, decide_true, beq_iff_eq]
      · simp only [h65, decide_false, beq_eq_false_iff_ne, ne_eq]
        intro h
        have := congrArg BitVec.toNat (add_left_cancel h)
        simp only [BitVec.toNat_ofNat] at this
        omega
    by_cases h65 : i + 1 = 65
    · simp only [h65, ↓reduceIte]
      refine (pc_cond_false hpc2 ?_).trans (by rw [Nat.add_assoc, b133_next])
      simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hcur1, hr132]
      rw [hc]; simp [h65]
    · simp only [h65, ↓reduceIte]; rw [← label_152_eq hp]
      refine pc_cond_true hpc2 ?_
      simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hcur1, hr132]
      rw [hc]; simp [h65]
  -- RDX one total on.
  · rw [NativeRustcX64.reg, hm2'.regs .rdx _ hrdx2]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show env2.regs .rdx = BitVec.ofNat 64 i from (hreg1 .rdx (by decide)).trans hrdx,
      BitVec.ofNat_add]
  -- The cursor one total on.
  · have hb := hm2'.bytesAt_write (r := 1) (o := 16) (n := 8) rfl (by omega) red1_findStk
    have := wordAt_of_bytesAt hb
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hcur1, e1] at this
    rwa [show reg m .rsp + BitVec.ofNat 64 16 = reg m .rsp + 16#64 from rfl] at this
  -- The kept registers.
  · have h := hm2'.regs r _ (hkeep2 r hr)
    by_cases hs : r = .rsp
    · subst hs
      rw [red1S_reg.1] at h
      refine h.trans ?_
      show env2.base 1 + BitVec.ofInt 64 0 = _
      simp [Env.base, env2, Env.ofMachine, m]
    · rw [red1S_reg.2 r (mem_allRegs r) hs] at h
      exact h.trans (hreg1 r (by rintro rfl; simp at hr))
  -- Total `i`: `add_mul`.
  · have hb := hm2'.bytesAt_write (r := 4) (o := 8 * t) (n := 8) rfl (by omega)
      (fun j hj ↦ red1_find t ht j hj)
    rw [amWords_get (env := env2) sb s hld hgw htt t ht] at hb
    have := wordAt_of_bytesAt hb
    rwa [show tb + BitVec.ofNat 64 (8 * t) = buf + BitVec.ofNat 64 (56 * i + 8 * t) by
      simp only [tb]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at this
  -- Every other byte kept.
  · rw [hm2'.get?_mem0_ro hwf2 ?_]
    · exact hmem1 a
    rintro ⟨w, hw, b, sz, hb, h1, h2⟩
    have hbnw := hin.bufNw
    unfold NoWrap at hbnw
    have hsnw := hin.stkNw
    unfold NoWrap at hsnw
    rcases red1_written w hw with ⟨hr4, hle⟩ | ⟨hr1, ho, hn⟩
    · rw [hr4] at hb
      simp only [env2, Env.ofMachine] at hb
      obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
      have htbn : (buf + BitVec.ofNat 64 (56 * i)).toNat = buf.toNat + 56 * i :=
        toNat_add_ofNat _ _ (by omega)
      have htbn' : tb.toNat = buf.toNat + 56 * i := htbn
      refine ha ?_
      unfold InRange
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
      omega
    · rw [hr1] at hb
      simp only [env2, Env.ofMachine] at hb
      obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
      have h16 : (reg m .rsp + 16#64).toNat = (reg m .rsp).toNat + 16 :=
        toNat_add_ofNat _ 16 (by omega)
      refine ha' ?_
      unfold InRange
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
      omega

/-- **The first reduction**: from `b129` at total `0`, the totals' cursor RDX at `buf`, their end R13
at `buf + 56 · 65`, the group's index `n` in RAX and `&groups` at `RSP + 32`, the machine reaches
`b131` with every total `i < 65` `add_mul` of slot `slot 0 i`'s `get` and the group's weight, RAX,
RSP, RBP, R13 and R15 kept, every byte outside the totals kept. -/
theorem red0_loop (hp : Placed code k) {sb : SkipBlock} {box buf gv gp : BitVec 64} {n : Nat}
    {gw : ℕ → BitVec 64} {tot : ℕ → ℕ → BitVec 64} (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + b129Offset)) (hin : RedIn st.data sb box buf gv gp n gw)
    (hr15 : reg st.data .r15 = box) (hrax : reg st.data .rax = BitVec.ofNat 64 n)
    (hstk : WordAt st.data.dmem (reg st.data .rsp + 32#64) 8 gv.toNat)
    (hrdi : reg st.data .rdi = 0#64) (hrdx : reg st.data .rdx = buf)
    (hr13 : reg st.data .r13 = buf + BitVec.ofNat 64 (56 * 65))
    (htot : ∀ i < 65, TotAt st.data.dmem buf i (tot i)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.data.df = st.data.df ∧ st'.pc = Host.addrOf (k + b131Offset) ∧
      (∀ r ∈ [Reg64.rax, .rsp, .rbp, .r13, .r15], reg st'.data r = reg st.data r) ∧
      (∀ i < 65, TotAt st'.data.dmem buf i (addMul 4 3 (tot i) (getW sb (slot 0 i)) gw)) ∧
      ∀ a, ¬ InRange buf 3640 a → st'.data.dmem.get? a = st.data.dmem.get? a) st := by
  set m0 := st.data with hm0
  have hbnw := hin.bufNw
  let new := fun i ↦ addMul 4 3 (tot i) (getW sb (slot 0 i)) gw
  -- After `i` totals: those below `i` added.
  let I : Nat → MachineState → Prop := fun t s ↦ ∃ i, t = 65 - i ∧ i < 65 ∧
    s.data.df = m0.df ∧ s.pc = Host.addrOf (k + b129Offset) ∧ reg s.data .rdi = BitVec.ofNat 64 i ∧
    reg s.data .rdx = buf + BitVec.ofNat 64 (56 * i) ∧
    (∀ r ∈ [Reg64.rax, .rsp, .rbp, .r13, .r15], reg s.data r = reg m0 r) ∧
    (∀ j < 65, TotAt s.data.dmem buf j (if j < i then new j else tot j)) ∧
    (∀ a, ¬ InRange buf 3640 a → s.data.dmem.get? a = m0.dmem.get? a) ∧
    Mapped s.data.dmem buf 3640
  refine loop I (fun t s ⟨i, ht, hi, hdf, hpc, hrdi, hrdx, hkeep, htot, hout, hmap⟩ ↦ ?_)
    ⟨0, rfl, by omega, rfl, hpc, hrdi, by rw [hrdx]; simp, fun _ _ ↦ rfl,
      fun j hj ↦ by simpa using htot j hj, fun _ _ ↦ rfl, hin.bufMap⟩
  have hk : ∀ r ∈ [Reg64.rax, .rsp, .rbp, .r13, .r15], reg s.data r = reg m0 r := hkeep
  have hrsp : reg s.data .rsp = reg m0 .rsp := hk .rsp (by simp)
  have hin' : RedIn s.data sb box buf gv gp n gw :=
    hin.congr hrsp (fun a ha _ ↦ hout a ha) hmap (mapped_congr (fun x hx ↦
      hout _ (not_inRange_of_apart hbnw hin.stkNw hin.apStk hx)) hin.stkMap)
  have hstk' : WordAt s.data.dmem (reg s.data .rsp + 32#64) 8 gv.toNat := by
    rw [hrsp]
    refine wordAt_congr (fun x hx ↦ ?_) hstk
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have := not_inRange_of_apart hbnw hin.stkNw hin.apStk (j := 32 + x) (by omega)
    exact hout _ this
  have hti : TotAt s.data.dmem buf i (tot i) := by
    have := htot i hi
    simpa using this
  refine (red0_iter hp hi s hpc hin' (by rw [hk .r15 (by simp), hr15])
    (by rw [hk .rax (by simp), hrax]) hstk' hrdi hrdx (by rw [hk .r13 (by simp), hr13]) hti).mono
    fun s' ⟨hdf', hpc', hrdi', hrdx', hkeep', htot', hout'⟩ ↦ ?_
  have hkeep'' : ∀ r ∈ [Reg64.rax, .rsp, .rbp, .r13, .r15], reg s'.data r = reg m0 r :=
    fun r hr ↦ (hkeep' r hr).trans (hk r hr)
  -- The totals: `i` added, the others kept.
  have htot'' : ∀ j < 65, TotAt s'.data.dmem buf j (if j < i + 1 then new j else tot j) := by
    intro j hj
    by_cases hji : j = i
    · subst hji
      simpa using htot'
    · have := (htot j hj).congr (d' := s'.data.dmem) fun t ht x hx ↦
        hout' _ (row_out hbnw hi hj hji ht hx)
      have hc : (if j < i + 1 then new j else tot j) = (if j < i then new j else tot j) := by
        split_ifs <;> first | rfl | omega
      rwa [hc]
  have hrow : ∀ a, ¬ InRange buf 3640 a → ¬ InRange (buf + BitVec.ofNat 64 (56 * i)) 56 a := by
    intro a ha hr
    refine ha ?_
    unfold InRange at hr ⊢
    have e : a - buf = (a - (buf + BitVec.ofNat 64 (56 * i))) + BitVec.ofNat 64 (56 * i) := by ring
    rw [e, toNat_add_ofNat _ _ (by omega)]
    omega
  have hout'' : ∀ a, ¬ InRange buf 3640 a → s'.data.dmem.get? a = m0.dmem.get? a :=
    fun a ha ↦ (hout' a (hrow a ha)).trans (hout a ha)
  by_cases h65 : i + 1 = 65
  · refine .inl ⟨hdf'.trans hdf, by rw [hpc']; simp only [h65, ↓reduceIte], hkeep'', fun j hj ↦ ?_, hout''⟩
    simpa [show j < i + 1 by omega] using htot'' j hj
  · refine .inr ⟨t - 1, by omega, i + 1, by omega, by omega, hdf'.trans hdf,
      by rw [hpc']; simp only [h65, ↓reduceIte], hrdi', hrdx', hkeep'', htot'', hout'', fun x hx ↦ ?_⟩
    -- The totals stay mapped: total `i` written, the rest kept.
    by_cases hr : 56 * i ≤ x ∧ x < 56 * i + 56
    · have := (htot' ((x - 56 * i) / 8) (by omega)).1 ((x - 56 * i) % 8) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add,
        show 56 * i + 8 * ((x - 56 * i) / 8) + (x - 56 * i) % 8 = x by omega] at this
    · rw [hout' _ ?_]
      · exact hmap x hx
      unfold InRange NoWrap at *
      bv_omega

/-- **The second reduction**: from `b132` at total `0` (RDX), the totals' cursor at `RSP + 16` on
`buf`, their end R13 at `buf + 56 · 65`, the group's index `n` in R12 and `&groups` in RAX, the
machine reaches `b134` with the cursor at the end, every total `i < 65` `add_mul` of slot
`slot 1 i`'s `get` and the group's weight, RAX, RCX, RSP, RBP and R12 to R15 kept, every byte
outside the totals and the cursor kept. -/
theorem red1_loop (hp : Placed code k) {sb : SkipBlock} {box buf gv gp : BitVec 64} {n : Nat}
    {gw : ℕ → BitVec 64} {tot : ℕ → ℕ → BitVec 64} (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + b132Offset)) (hin : RedIn st.data sb box buf gv gp n gw)
    (hr15 : reg st.data .r15 = box) (hr12 : reg st.data .r12 = BitVec.ofNat 64 n)
    (hrax : reg st.data .rax = gv) (hrdx : reg st.data .rdx = 0#64)
    (hcur : WordAt st.data.dmem (reg st.data .rsp + 16#64) 8 buf.toNat)
    (hr13 : reg st.data .r13 = buf + BitVec.ofNat 64 (56 * 65))
    (htot : ∀ i < 65, TotAt st.data.dmem buf i (tot i)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.data.df = st.data.df ∧ st'.pc = Host.addrOf (k + b134Offset) ∧
      WordAt st'.data.dmem (reg st.data .rsp + 16#64) 8 (buf + BitVec.ofNat 64 (56 * 65)).toNat ∧
      (∀ r ∈ [Reg64.rax, .rcx, .rsp, .rbp, .r12, .r13, .r14, .r15], reg st'.data r = reg st.data r) ∧
      (∀ i < 65, TotAt st'.data.dmem buf i (addMul 4 3 (tot i) (getW sb (slot 1 i)) gw)) ∧
      ∀ a, ¬ InRange buf 3640 a → ¬ InRange (reg st.data .rsp + 16#64) 8 a →
        st'.data.dmem.get? a = st.data.dmem.get? a) st := by
  set m0 := st.data with hm0
  have hbnw := hin.bufNw
  have hsnw := hin.stkNw
  unfold NoWrap at hbnw hsnw
  let new := fun i ↦ addMul 4 3 (tot i) (getW sb (slot 1 i)) gw
  let cur := reg m0 .rsp + 16#64
  have hcurIn : ∀ a, InRange cur 8 a → InRange (reg m0 .rsp) 40 a := by
    intro a h
    unfold InRange at h ⊢
    have e : a - reg m0 .rsp = (a - cur) + 16#64 := by simp only [cur]; ring
    rw [e, toNat_add_ofNat _ 16 (by omega)]
    omega
  -- After `i` totals: those below `i` added, the cursor on total `i`.
  let I : Nat → MachineState → Prop := fun t s ↦ ∃ i, t = 65 - i ∧ i < 65 ∧
    s.data.df = m0.df ∧ s.pc = Host.addrOf (k + b132Offset) ∧ reg s.data .rdx = BitVec.ofNat 64 i ∧
    WordAt s.data.dmem cur 8 (buf + BitVec.ofNat 64 (56 * i)).toNat ∧
    (∀ r ∈ [Reg64.rax, .rcx, .rsp, .rbp, .r12, .r13, .r14, .r15], reg s.data r = reg m0 r) ∧
    (∀ j < 65, TotAt s.data.dmem buf j (if j < i then new j else tot j)) ∧
    (∀ a, ¬ InRange buf 3640 a → ¬ InRange cur 8 a → s.data.dmem.get? a = m0.dmem.get? a) ∧
    Mapped s.data.dmem buf 3640
  refine loop I (fun t s ⟨i, ht, hi, hdf, hpc, hrdx, hcur, hkeep, htot, hout, hmap⟩ ↦ ?_)
    ⟨0, rfl, by omega, rfl, hpc, hrdx, by simpa using hcur, fun _ _ ↦ rfl,
      fun j hj ↦ by simpa using htot j hj, fun _ _ _ ↦ rfl, hin.bufMap⟩
  have hk : ∀ r ∈ [Reg64.rax, .rcx, .rsp, .rbp, .r12, .r13, .r14, .r15], reg s.data r = reg m0 r :=
    hkeep
  have hrsp : reg s.data .rsp = reg m0 .rsp := hk .rsp (by simp)
  -- The stack stays mapped: the cursor written, the rest kept.
  have hsmap : Mapped s.data.dmem (reg m0 .rsp) 40 := by
    intro x hx
    by_cases hc : 16 ≤ x ∧ x < 24
    · have := hcur.1 (x - 16) (by omega)
      rwa [show cur + BitVec.ofNat 64 (x - 16) = reg m0 .rsp + BitVec.ofNat 64 x by
        simp only [cur]; rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
          ← BitVec.ofNat_add, show 16 + (x - 16) = x by omega]] at this
    · rw [hout _ (not_inRange_of_apart hbnw hin.stkNw hin.apStk hx) ?_]
      · exact hin.stkMap x hx
      unfold InRange
      have e : reg m0 .rsp + BitVec.ofNat 64 x - cur = BitVec.ofNat 64 x - 16#64 := by
        simp only [cur]; ring
      rw [e]
      bv_omega
  have hin' : RedIn s.data sb box buf gv gp n gw :=
    hin.congr hrsp (fun a ha hs ↦ hout a ha (fun h ↦ hs (hcurIn a h))) hmap hsmap
  have hti : TotAt s.data.dmem buf i (tot i) := by
    have := htot i hi
    simpa using this
  refine (red1_iter hp hi s hpc hin' (by rw [hk .r15 (by simp), hr15])
    (by rw [hk .r12 (by simp), hr12]) (by rw [hk .rax (by simp), hrax]) hrdx (by rw [hrsp]; exact hcur)
    (by rw [hk .r13 (by simp), hr13]) hti).mono
    fun s' ⟨hdf', hpc', hrdx', hcur', hkeep', htot', hout'⟩ ↦ ?_
  rw [hrsp] at hcur' hout'
  have hkeep'' : ∀ r ∈ [Reg64.rax, .rcx, .rsp, .rbp, .r12, .r13, .r14, .r15],
      reg s'.data r = reg m0 r := fun r hr ↦ (hkeep' r hr).trans (hk r hr)
  -- The totals: `i` added, the others kept.
  have hcurOut : ∀ {j t x : Nat}, j < 65 → t < 7 → x < 8 →
      ¬ InRange cur 8 (buf + BitVec.ofNat 64 (56 * j + 8 * t) + BitVec.ofNat 64 x) := by
    intro j t x hj ht hx h
    have h' := hcurIn _ h
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h'
    exact not_inRange_of_apart hin.stkNw hbnw (Or.symm hin.apStk) (by omega) h'
  have htot'' : ∀ j < 65, TotAt s'.data.dmem buf j (if j < i + 1 then new j else tot j) := by
    intro j hj
    by_cases hji : j = i
    · subst hji
      simpa using htot'
    · have := (htot j hj).congr (d' := s'.data.dmem) fun t ht x hx ↦
        hout' _ (row_out hin.bufNw hi hj hji ht hx) (hcurOut hj ht hx)
      have hc : (if j < i + 1 then new j else tot j) = (if j < i then new j else tot j) := by
        split_ifs <;> first | rfl | omega
      rwa [hc]
  have hrow : ∀ a, ¬ InRange buf 3640 a → ¬ InRange (buf + BitVec.ofNat 64 (56 * i)) 56 a := by
    intro a ha hr
    refine ha ?_
    unfold InRange at hr ⊢
    have e : a - buf = (a - (buf + BitVec.ofNat 64 (56 * i))) + BitVec.ofNat 64 (56 * i) := by ring
    rw [e, toNat_add_ofNat _ _ (by omega)]
    omega
  have hout'' : ∀ a, ¬ InRange buf 3640 a → ¬ InRange cur 8 a →
      s'.data.dmem.get? a = m0.dmem.get? a :=
    fun a ha hc ↦ (hout' a (hrow a ha) hc).trans (hout a ha hc)
  have hmap' : Mapped s'.data.dmem buf 3640 := by
    intro x hx
    by_cases hr : 56 * i ≤ x ∧ x < 56 * i + 56
    · have := (htot' ((x - 56 * i) / 8) (by omega)).1 ((x - 56 * i) % 8) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add,
        show 56 * i + 8 * ((x - 56 * i) / 8) + (x - 56 * i) % 8 = x by omega] at this
    · rw [hout' _ ?_ ?_]
      · exact hmap x hx
      · unfold InRange at *
        bv_omega
      · intro h
        exact not_inRange_of_apart hin.stkNw hbnw (Or.symm hin.apStk) hx (hcurIn _ h)
  by_cases h65 : i + 1 = 65
  · refine .inl ⟨hdf'.trans hdf, by rw [hpc']; simp only [h65, ↓reduceIte], by rw [← h65]; exact hcur', hkeep'',
      fun j hj ↦ ?_, hout''⟩
    simpa [show j < i + 1 by omega] using htot'' j hj
  · exact .inr ⟨t - 1, by omega, i + 1, by omega, by omega, hdf'.trans hdf,
      by rw [hpc']; simp only [h65, ↓reduceIte], hrdx', hcur', hkeep'', htot'', hout'', hmap'⟩

theorem label_57_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_57" = Host.addrOf (k + b172Offset) :=
  hp.label (j := b172Offset) (by decide +kernel)

theorem label_153_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_153" = Host.addrOf (k + b173Offset) :=
  hp.label (j := b173Offset) (by decide +kernel)

/-- **A bounds check's panic** (`b172`, `b173`): from a block run from `bndS` that calls the stop
entry `l`, the call's return address and the word above it mapped. -/
theorem bnd_stop {blk : List Directive} {kb : Nat} {S' : SState} {l : Label}
    (hk : blk.IsInfixAt Host.prog kb) (hx : exec blk bndS = some (S', .call l)) (hl : l ∈ stopEntries)
    {st : MachineState} (hpc : st.pc = Host.addrOf kb)
    (hM : Mapped st.data.dmem (reg st.data .rsp - 8#64) 16)
    (hN : NoWrap (reg st.data .rsp - 8#64) 16) :
    Eventually (step1 Host.exe) AtStop st := by
  let env : Env := Env.ofMachine st.data [(reg st.data .rsp - 8#64, 16)] (fun _ ↦ 0)
    (Host.addrOf (kb + blk.length)).toBitVec
  have hwf : env.WF := Env.wf_of ⟨⟨hM, hN⟩, trivial⟩ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
  have hm : Match env bndS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = reg st.data .rsp - 8#64 + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
  exact exec_at hk hx hwf (fun _ _ ↦ rfl) hpc hm fun st2 _ hpc2 ↦ .done _ ⟨l, hl, hpc2.1⟩

/-- **The first reduction's bounds check fails** (`b129`): the group's index `n` in RAX is at least
`groups.len()` `nG`, at `&groups + 16` (`&groups` at `RSP + 32`): `panic_bounds_check`. -/
theorem chk0_stop (hp : Placed code k) {gv : BitVec 64} {n nG : Nat} (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + b129Offset)) (hrax : reg st.data .rax = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hstk : WordAt st.data.dmem (reg st.data .rsp + 32#64) 8 gv.toNat)
    (hnG : WordAt st.data.dmem (gv + 16#64) 8 nG) (hle : nG ≤ n)
    (hsM : Mapped st.data.dmem (reg st.data .rsp) 40) (hsN : NoWrap (reg st.data .rsp) 40)
    (hgvM : Mapped st.data.dmem gv 24) (hgvN : NoWrap gv 24)
    (hsM8 : Mapped st.data.dmem (reg st.data .rsp - 8#64) 16)
    (hsN8 : NoWrap (reg st.data .rsp - 8#64) 16) :
    Eventually (step1 Host.exe) AtStop st := by
  set m := st.data with hm
  have hnG64 : nG < 2 ^ 64 := hnG.2 ▸ ProverX64V3Clmul.Pool.GPowers.wordOf_lt _ _ 8
  let env1 : Env := { Env.ofMachine m [(reg m .rsp, 40), (gv, 24)] with roRegions := [0, 1] }
  have hwf1 : env1.WFRo := by
    refine Env.wf_of_ro ⟨⟨hsM, hsN⟩, ⟨hgvM, hgvN⟩, trivial⟩ ?_
    intro r r' _ _ _ _ hr _ h1 _
    have : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (by simp only [env1, List.mem_cons, List.not_mem_nil]; omega) hr
  have hm1 : Match env1 chk0S m := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg m .rsp = reg m .rsp + BitVec.ofInt 64 0
      simp
    · show env1.load 0 32 8 = gv + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
      exact load_of_wordAt (env := env1) rfl hstk
  obtain ⟨hx1, hmem1, hregs1⟩ := chk0_out
  refine exec_at_ro (b129_at hp) chk0.run hwf1 (fun _ h ↦ by rw [hx1] at h; cases h) hpc hm1
    fun st1 hm1' hpc1 ↦ ?_
  have hpc1 : st1.pc = Host.addrOf (k + b172Offset) := by
    rw [hx1] at hpc1
    refine (pc_cond_true hpc1 ?_).trans (label_57_eq hp)
    have hl : env1.load 1 16 8 = BitVec.ofNat 64 nG := by
      rw [load_of_wordAt (env := env1) (x := BitVec.ofNat 64 nG) rfl
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnG64]; exact hnG)]
    have hr : env1.regs .rax = BitVec.ofNat 64 n := hrax
    simp only [SBool.eval, CmpOp.apply, Sym.eval, hl, hr, low_W64]
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnG64, Nat.mod_eq_of_lt hn,
      show ¬ n < nG by omega, decide_false, Bool.not_false]
  have hmem1 : ∀ a, st1.data.dmem.get? a = m.dmem.get? a := fun a ↦
    hm1'.get?_mem0_ro hwf1 fun ⟨w, hw, _⟩ ↦ by rw [hmem1] at hw; cases hw
  have hrsp1 : reg st1.data .rsp = reg m .rsp := by
    have h := hm1'.regs .rsp _ (hregs1 .rsp (mem_allRegs _) (by decide))
    rw [chk0S_reg.1] at h
    refine h.trans ?_
    show env1.base 0 + BitVec.ofInt 64 0 = _
    simp [Env.base, env1, Env.ofMachine]
  refine bnd_stop (b172_in_code.trans hp.1 (by decide)) (bnd0_out ▸ bnd0.run) (by simp [stopEntries])
    hpc1 ?_ (by rw [hrsp1]; exact hsN8)
  rw [hrsp1]
  exact mapped_congr (fun i _ ↦ hmem1 _) hsM8

/-- **The second reduction's bounds check fails** (`b132`): the group's index `n` in R12 is at least
`groups.len()` `nG`, at `&groups + 16` (`&groups` in RAX): `panic_bounds_check`. -/
theorem chk1_stop (hp : Placed code k) {gv : BitVec 64} {n nG : Nat} (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + b132Offset)) (hr12 : reg st.data .r12 = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hrax : reg st.data .rax = gv)
    (hnG : WordAt st.data.dmem (gv + 16#64) 8 nG) (hle : nG ≤ n)
    (hsM : Mapped st.data.dmem (reg st.data .rsp) 40) (hsN : NoWrap (reg st.data .rsp) 40)
    (hgvM : Mapped st.data.dmem gv 24) (hgvN : NoWrap gv 24)
    (hsM8 : Mapped st.data.dmem (reg st.data .rsp - 8#64) 16)
    (hsN8 : NoWrap (reg st.data .rsp - 8#64) 16) :
    Eventually (step1 Host.exe) AtStop st := by
  set m := st.data with hm
  have hnG64 : nG < 2 ^ 64 := hnG.2 ▸ ProverX64V3Clmul.Pool.GPowers.wordOf_lt _ _ 8
  let env1 : Env := { Env.ofMachine m [(reg m .rsp, 40), (gv, 24)] with roRegions := [0, 1] }
  have hwf1 : env1.WFRo := by
    refine Env.wf_of_ro ⟨⟨hsM, hsN⟩, ⟨hgvM, hgvN⟩, trivial⟩ ?_
    intro r r' _ _ _ _ hr _ h1 _
    have : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (by simp only [env1, List.mem_cons, List.not_mem_nil]; omega) hr
  have hm1 : Match env1 chk1S m := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg m .rsp = reg m .rsp + BitVec.ofInt 64 0
      simp
    · show reg m .rax = gv + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
      exact hrax
  obtain ⟨hx1, hmem1, hregs1⟩ := chk1_out
  refine exec_at_ro (b132_at hp) chk1.run hwf1 (fun _ h ↦ by rw [hx1] at h; cases h) hpc hm1
    fun st1 hm1' hpc1 ↦ ?_
  have hpc1 : st1.pc = Host.addrOf (k + b173Offset) := by
    rw [hx1] at hpc1
    refine (pc_cond_true hpc1 ?_).trans (label_153_eq hp)
    have hl : env1.load 1 16 8 = BitVec.ofNat 64 nG := by
      rw [load_of_wordAt (env := env1) (x := BitVec.ofNat 64 nG) rfl
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnG64]; exact hnG)]
    have hr : env1.regs .r12 = BitVec.ofNat 64 n := hr12
    simp only [SBool.eval, CmpOp.apply, Sym.eval, hl, hr, low_W64]
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnG64, Nat.mod_eq_of_lt hn,
      show ¬ n < nG by omega, decide_false, Bool.not_false]
  have hmem1 : ∀ a, st1.data.dmem.get? a = m.dmem.get? a := fun a ↦
    hm1'.get?_mem0_ro hwf1 fun ⟨w, hw, _⟩ ↦ by rw [hmem1] at hw; cases hw
  have hrsp1 : reg st1.data .rsp = reg m .rsp := by
    have h := hm1'.regs .rsp _ (hregs1 .rsp (mem_allRegs _) (by decide))
    rw [chk1S_reg.1] at h
    refine h.trans ?_
    show env1.base 0 + BitVec.ofInt 64 0 = _
    simp [Env.base, env1, Env.ofMachine]
  refine bnd_stop (b173_in_code.trans hp.1 (by decide)) (bnd1_out ▸ bnd1.run) (by simp [stopEntries])
    hpc1 ?_ (by rw [hrsp1]; exact hsN8)
  rw [hrsp1]
  exact mapped_congr (fun i _ ↦ hmem1 _) hsM8

/-- **A task's reductions** (`prover.rs:382-386`): from `b127`, with the totals' length `65` at
`RSP + 488`, the row at `RSP + 472`, the totals' buffer `buf` at `RSP + 16`, the task closure `fc`
at `RSP + 240` (`&groups` at `fc + 24`), the next task at `RSP + 480` and the claim's end at
`RSP + 248`, `groups.len()` `nG` at `gv + 16`, and each group's weights readable when its index is
below `nG` (`RedIn` at `2 row` and `2 row + 1`): a stop (`panic_bounds_check`, when an index is not
below `nG`), or the machine
reaches the next task's `b44` (or the return, `b135`, after the claim's last task), R14 `RSP + 3816`, with total
`i < 65` `add_mul` of slot `slot 0 i`'s `get` times group `2 row`'s weight, then of slot
`slot 1 i`'s times group `2 row + 1`'s; RDI the next task, R12 and R13 reloaded, RSP, RBP and R15
kept; every byte outside the totals, `RSP + 32` and `RSP + 16` kept, and mapped memory mapped. -/
theorem reduce_task (hp : Placed code k) {sb : SkipBlock} {box buf gv gp fc next stop : BitVec 64}
    {row : Nat} {gs : ℕ → ℕ → BitVec 64} {tot : ℕ → ℕ → BitVec 64} (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + b127Offset))
    {nG : Nat} (hnG : WordAt st.data.dmem (gv + 16#64) 8 nG)
    (hin0 : 2 * row < nG → RedIn st.data sb box buf gv gp (2 * row) (gs (2 * row)))
    (hin1 : 2 * row + 1 < nG → RedIn st.data sb box buf gv gp (2 * row + 1) (gs (2 * row + 1)))
    (hgvM : Mapped st.data.dmem gv 24) (hgvN : NoWrap gv 24)
    (hsgv : Apart (reg st.data .rsp) 40 gv 24) (hbufN : NoWrap buf 3640)
    (hr15 : reg st.data .r15 = box) (hrow : 2 * row + 1 < 2 ^ 64)
    (hsM : Mapped st.data.dmem (reg st.data .rsp) 512) (hsN : NoWrap (reg st.data .rsp) 512)
    (hsM8 : Mapped st.data.dmem (reg st.data .rsp - 8#64) 16)
    (hsN8 : NoWrap (reg st.data .rsp - 8#64) 16) (hsb8 : Apart buf 3640 (reg st.data .rsp - 8#64) 16)
    (hfM : Mapped st.data.dmem fc 32) (hfN : NoWrap fc 32) (hsf : Apart (reg st.data .rsp) 512 fc 32)
    (hsb : Apart buf 3640 (reg st.data .rsp) 512)
    (hlen : WordAt st.data.dmem (reg st.data .rsp + 488#64) 8 65)
    (hrw : WordAt st.data.dmem (reg st.data .rsp + 472#64) 8 row)
    (hbuf : WordAt st.data.dmem (reg st.data .rsp + 16#64) 8 buf.toNat)
    (hfc : WordAt st.data.dmem (reg st.data .rsp + 240#64) 8 fc.toNat)
    (hgv : WordAt st.data.dmem (fc + 24#64) 8 gv.toNat)
    (hnext : WordAt st.data.dmem (reg st.data .rsp + 480#64) 8 next.toNat)
    (hstop : WordAt st.data.dmem (reg st.data .rsp + 248#64) 8 stop.toNat)
    (htot : ∀ i < 65, TotAt st.data.dmem buf i (tot i)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ st'.data.df = st.data.df ∧
      st'.pc = (if next = stop then Host.addrOf (k + b135Offset) else Host.addrOf (k + b44Offset)) ∧
      reg st'.data .rdi = next ∧ reg st'.data .r13 = fc ∧
      reg st'.data .r12 = BitVec.ofNat 64 (wordOf st.data.dmem (reg st.data .rsp + 464#64) 8) ∧
      (∀ r ∈ [Reg64.rsp, .rbp, .r15], reg st'.data r = reg st.data r) ∧
      reg st'.data .r14 = reg st.data .rsp + 3816#64 ∧
      (∀ i < 65, TotAt st'.data.dmem buf i
        (addMul 4 3 (addMul 4 3 (tot i) (getW sb (slot 0 i)) (gs (2 * row)))
          (getW sb (slot 1 i)) (gs (2 * row + 1)))) ∧
      (∀ a, ¬ InRange buf 3640 a → ¬ InRange (reg st.data .rsp + 32#64) 8 a →
        ¬ InRange (reg st.data .rsp + 16#64) 8 a → st'.data.dmem.get? a = st.data.dmem.get? a) ∧
      Kept st.data.dmem st'.data.dmem) st := by
  set m := st.data with hm
  set sp := reg m .rsp with hsp
  have hsnw := hsN
  unfold NoWrap at hsnw
  have hbnw := hbufN
  unfold NoWrap at hbnw
  -- The frame: memory as in `m` but for the totals, `RSP + 32` and `RSP + 16`.
  let F : DataMem → Prop := fun d ↦ ∀ a, ¬ InRange buf 3640 a → ¬ InRange (sp + 32#64) 8 a →
    ¬ InRange (sp + 16#64) 8 a → d.get? a = m.dmem.get? a
  -- A stack word at `o ≥ 40` is outside all three.
  have hout3 : ∀ {o y : Nat}, 40 ≤ o → o + y < 512 →
      ¬ InRange buf 3640 (sp + BitVec.ofNat 64 (o + y)) ∧
      ¬ InRange (sp + 32#64) 8 (sp + BitVec.ofNat 64 (o + y)) ∧
      ¬ InRange (sp + 16#64) 8 (sp + BitVec.ofNat 64 (o + y)) := by
    intro o y ho hy
    refine ⟨not_inRange_of_apart hbnw hsN hsb hy, ?_, ?_⟩ <;> unfold InRange <;> bv_omega
  have hstkw : ∀ {d : DataMem} {o x : Nat}, 40 ≤ o → o + 8 ≤ 512 → F d →
      WordAt m.dmem (sp + BitVec.ofNat 64 o) 8 x → WordAt d (sp + BitVec.ofNat 64 o) 8 x := by
    intro d o x ho hl hF hw
    refine wordAt_congr (fun y hy ↦ ?_) hw
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨h1, h2, h3⟩ := hout3 (y := y) ho (by omega)
    exact hF _ h1 h2 h3
  have hFm : F m.dmem := fun _ _ _ _ ↦ rfl
  have hrowlt : row < 2 ^ 64 := by omega
  have hz : BitVec.ofInt 64 0 = 0#64 := by decide
  -- `b127`: the length is not zero.
  have hwf1 := stkEnv_wf hsM hsN
  obtain ⟨hx1, hmem1, hrax1, hrcx1, hk1⟩ := rd127_out
  have hl488 : (stkEnv m).load 0 488 8 = 65#64 :=
    load_of_wordAt (env := stkEnv m) rfl (by simpa using hlen)
  have hl472 : (stkEnv m).load 0 472 8 = BitVec.ofNat 64 row :=
    load_of_wordAt (env := stkEnv m) rfl
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrowlt]; exact hrw)
  refine exec_at_ro (b127_at hp) rd127.run hwf1 (fun _ h ↦ by rw [hx1] at h; cases h) hpc
    (stkEnv_match m) fun st1 hm1 hpc1 ↦ ?_
  have hpc1 : st1.pc = Host.addrOf (k + b128Offset) := by
    rw [hx1] at hpc1
    refine (pc_cond_false hpc1 ?_).trans (by rw [Nat.add_assoc, b127_next])
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hl488]
    decide
  obtain ⟨hmem1', hreg1'⟩ := stk_after hwf1 hm1 hmem1
  have hreg1 : ∀ r, r ≠ .rax → r ≠ .rcx → reg st1.data r = reg m r := fun r h1 h2 ↦
    hreg1' r (hk1 r (mem_allRegs r) h1 h2)
  have hrax1' : reg st1.data .rax = BitVec.ofNat 64 row := by
    rw [NativeRustcX64.reg, hm1.regs .rax _ hrax1]; exact hl472
  have hrcx1' : reg st1.data .rcx = 65#64 := by
    rw [NativeRustcX64.reg, hm1.regs .rcx _ hrcx1]; exact hl488
  have hrsp1 : reg st1.data .rsp = sp := hreg1 .rsp (by decide) (by decide)
  -- `b128`: the totals' end, twice the row, `&groups` at `RSP + 32`.
  set d1 := st1.data with hd1
  let env2 : Env := { Env.ofMachine d1 [(sp, 512), (fc, 32)] with roRegions := [1] }
  have hwf2 : env2.WFRo := by
    refine Env.wf_of_ro ⟨⟨mapped_congr (fun x _ ↦ hmem1' _) hsM, hsN⟩,
      ⟨mapped_congr (fun x _ ↦ hmem1' _) hfM, hfN⟩, trivial⟩ ?_
    intro r r' b b' l l' hr hne h1 h2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by simp only [env2, List.mem_cons, List.not_mem_nil] at hr; omega
    subst hr0
    simp only [env2, Env.ofMachine] at h1 h2
    obtain ⟨rfl, rfl⟩ := Option.some.inj h1 |> Prod.mk.inj
    interval_cases r'
    · exact absurd rfl hne
    · obtain ⟨rfl, rfl⟩ := Option.some.inj h2 |> Prod.mk.inj
      exact hsf
  have hfc2 : env2.load 0 240 8 = fc :=
    load_of_wordAt (env := env2) rfl (wordAt_congr (fun _ _ ↦ hmem1' _) hfc)
  have hbuf2 : env2.load 0 16 8 = buf :=
    load_of_wordAt (env := env2) rfl (wordAt_congr (fun _ _ ↦ hmem1' _) hbuf)
  have hgv2 : env2.load 1 24 8 = gv :=
    load_of_wordAt (env := env2) rfl (wordAt_congr (fun _ _ ↦ hmem1' _) hgv)
  have hm2 : Match env2 b128S d1 := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg d1 .rsp = sp + BitVec.ofInt 64 0
      rw [hz, BitVec.add_zero, hrsp1]
    · show env2.load 0 240 8 = fc + BitVec.ofInt 64 0
      rw [hz, BitVec.add_zero, hfc2]
  obtain ⟨hx2, hmem2, hrax2, hrdx2, hrdi2, hr132, hk2⟩ := rd128_out
  refine exec_at_ro (b128_at hp) rd128.run hwf2 (fun _ h ↦ by rw [hx2] at h; cases h) hpc1 hm2
    fun st2 hm2' hpc2 ↦ ?_
  have hpc2 : st2.pc = Host.addrOf (k + b129Offset) := by
    rw [hx2] at hpc2; exact hpc2.trans (by rw [Nat.add_assoc, b128_next])
  have hreg2 : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rdi → r ≠ .r13 →
      reg st2.data r = reg m r := by
    intro r h1 h2 h3 h4 h5
    have h := hm2'.regs r _ (hk2 r (mem_allRegs r) h1 h2 h3 h4 h5)
    by_cases hs : r = .rsp
    · subst hs
      rw [b128S_reg.1] at h
      refine h.trans ?_
      show env2.base 0 + BitVec.ofInt 64 0 = _
      simp [Env.base, env2, Env.ofMachine, hsp]
    · rw [b128S_reg.2 r (mem_allRegs r) hs] at h
      exact h.trans (hreg1 r h1 h2)
  have hrsp2 : reg st2.data .rsp = sp := hreg2 .rsp (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have hrax2' : reg st2.data .rax = BitVec.ofNat 64 (2 * row) := by
    rw [NativeRustcX64.reg, hm2'.regs .rax _ hrax2]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show env2.regs .rax = BitVec.ofNat 64 row from hrax1', two_mul, BitVec.ofNat_add]
  have hrdx2' : reg st2.data .rdx = buf := by
    rw [NativeRustcX64.reg, hm2'.regs .rdx _ hrdx2]; exact hbuf2
  have hrdi2' : reg st2.data .rdi = 0#64 := by
    rw [NativeRustcX64.reg, hm2'.regs .rdi _ hrdi2]; rfl
  have hr132' : reg st2.data .r13 = buf + BitVec.ofNat 64 (56 * 65) := by
    rw [NativeRustcX64.reg, hm2'.regs .r13 _ hr132]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hbuf2]
    rw [show env2.regs .rcx = 65#64 from hrcx1']
    rfl
  have hgv32 : WordAt st2.data.dmem (sp + 32#64) 8 gv.toNat := by
    have hb := hm2'.bytesAt_write (r := 0) (o := 32) (n := 8) (v := .load 1 24 8) rfl (by omega)
      (fun j hj ↦ by rw [hmem2]; simp [findWrite]; omega)
    have := wordAt_of_bytesAt hb
    simp only [Sym.eval, hgv2] at this
    exact this
  have hmem2' : ∀ a, ¬ InRange (sp + 32#64) 8 a → st2.data.dmem.get? a = m.dmem.get? a := by
    intro a ha
    rw [hm2'.get?_mem0_ro hwf2 ?_]
    · exact hmem1' a
    rintro ⟨w, hw, b, sz, hb, h1, h2⟩
    rw [hmem2] at hw
    simp only [List.mem_singleton] at hw
    subst hw
    simp only [env2, Env.ofMachine] at hb
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
    refine ha ?_
    unfold InRange
    bv_omega
  have hkept2 : Kept m.dmem st2.data.dmem := fun a ha ↦ by
    have := hm2'.kept_ro hwf2 a (by rw [show env2.mem0 = d1.dmem from rfl, hmem1' a]; exact ha)
    exact this
  -- `gv`'s header is off `RSP + 32` and `RSP + 16`.
  have hsN40 : NoWrap sp 40 := by unfold NoWrap at hsN ⊢; omega
  have hgv32' : ∀ y < 24, ¬ InRange (sp + 32#64) 8 (gv + BitVec.ofNat 64 y) := fun y hy h ↦
    not_inRange_of_apart hsN40 hgvN hsgv hy (by unfold InRange at h ⊢; bv_omega)
  have hgv16' : ∀ y < 24, ¬ InRange (sp + 16#64) 8 (gv + BitVec.ofNat 64 y) := fun y hy h ↦
    not_inRange_of_apart hsN40 hgvN hsgv hy (by unfold InRange at h ⊢; bv_omega)
  -- The first bounds check: an index past `groups.len()` panics.
  by_cases h0 : 2 * row < nG
  swap
  · refine (chk0_stop hp st2 hpc2 hrax2' (by omega) (by rw [hrsp2]; exact hgv32)
      (wordAt_congr (fun y hy ↦ ?_) hnG) (by omega) (by rw [hrsp2]; exact fun x hx ↦ hkept2 _ (hsM x (by omega)))
      (by rw [hrsp2]; unfold NoWrap at hsN ⊢; omega) (fun x hx ↦ hkept2 _ (hgvM x hx)) hgvN
      (by rw [hrsp2]; exact fun x hx ↦ hkept2 _ (hsM8 x hx)) (by rw [hrsp2]; exact hsN8)).mono
      fun _ h ↦ .inl h
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hmem2' _ (hgv32' _ (by omega))
  -- The first reduction.
  have hnot32 : ∀ a, ¬ InRange buf 3640 a → ¬ InRange sp 40 a → ¬ InRange (sp + 32#64) 8 a := by
    intro a _ h h'
    refine h ?_
    unfold InRange at h' ⊢
    bv_omega
  have hin0' : RedIn st2.data sb box buf gv gp (2 * row) (gs (2 * row)) :=
    (hin0 h0).congr hrsp2 (fun a ha hs ↦ hmem2' a (hnot32 a ha hs))
      (fun x hx ↦ hkept2 _ ((hin0 h0).bufMap x hx)) (fun x hx ↦ hkept2 _ ((hin0 h0).stkMap x hx))
  have hbufout : ∀ {a : BitVec 64}, InRange buf 3640 a → ¬ InRange (sp + 32#64) 8 a := by
    intro a h h'
    have hsr : InRange sp 512 a := by unfold InRange at h' ⊢; bv_omega
    have e : a = sp + BitVec.ofNat 64 (a - sp).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    rw [e] at h
    exact not_inRange_of_apart hbnw hsN hsb hsr h
  have htot2 : ∀ i < 65, TotAt st2.data.dmem buf i (tot i) := fun i hi ↦
    (htot i hi).congr fun t ht x hx ↦ hmem2' _ (hbufout (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_ofNat (by omega) (by norm_num)))
  refine (red0_loop hp st2 hpc2 hin0' (by rw [hreg2 .r15 (by decide) (by decide) (by decide)
    (by decide) (by decide), hr15]) hrax2' (by rw [hrsp2]; exact hgv32) hrdi2' hrdx2' hr132'
    htot2).bind fun st3 ⟨hdf3, hpc3, hk3, htot3, hout3'⟩ ↦ ?_
  -- After the first reduction: the stack mapped, `&groups` still at `RSP + 32`.
  have hrsp3 : reg st3.data .rsp = sp := (hk3 .rsp (by simp)).trans hrsp2
  have hF3 : F st3.data.dmem := fun a ha h32 _ ↦ (hout3' a ha).trans (hmem2' a h32)
  have hsM3 : Mapped st3.data.dmem sp 512 := fun x hx ↦ by
    rw [hout3' _ (not_inRange_of_apart hbnw hsN hsb hx)]
    exact hkept2 _ (hsM x hx)
  have hnot16 : ∀ a, ¬ InRange buf 3640 a → ¬ InRange sp 40 a → ¬ InRange (sp + 16#64) 8 a := by
    intro a _ h h'
    refine h ?_
    unfold InRange at h' ⊢
    bv_omega
  -- `b131`: the second group's index in R12, `&groups` in RAX.
  have hwf3 := stkEnv_wf (m := st3.data) (by rw [hrsp3]; exact hsM3) (by rw [hrsp3]; exact hsN)
  obtain ⟨hx4, hmem4, hrax4, hrdx4, hr124, hr144, hk4⟩ := rd131_out
  have hl32 : (stkEnv st3.data).load 0 32 8 = gv := by
    refine load_of_wordAt (env := stkEnv st3.data) rfl ?_
    show WordAt st3.data.dmem (reg st3.data .rsp + BitVec.ofNat 64 32) 8 gv.toNat
    rw [hrsp3]
    refine wordAt_congr (fun y hy ↦ hout3' _ fun h ↦ hbufout h ?_) hgv32
    exact inRange_ofNat hy (by norm_num)
  refine exec_at_ro (b131_at hp) rd131.run hwf3 (fun _ h ↦ by rw [hx4] at h; cases h) hpc3
    (stkEnv_match st3.data) fun st4 hm4 hpc4 ↦ ?_
  have hpc4 : st4.pc = Host.addrOf (k + b132Offset) := by
    rw [hx4] at hpc4; exact hpc4.trans (by rw [Nat.add_assoc, b131_next])
  obtain ⟨hmem4', hreg4'⟩ := stk_after hwf3 hm4 hmem4
  have hreg4 : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .r12 → r ≠ .r14 →
      reg st4.data r = reg st3.data r := fun r h1 h2 h3 h4 ↦
    hreg4' r (hk4 r (mem_allRegs r) h1 h2 h3 h4)
  have hrsp4 : reg st4.data .rsp = sp :=
    (hreg4 .rsp (by decide) (by decide) (by decide) (by decide)).trans hrsp3
  have hrax4' : reg st4.data .rax = gv := by
    rw [NativeRustcX64.reg, hm4.regs .rax _ hrax4]; exact hl32
  have hrdx4' : reg st4.data .rdx = 0#64 := by
    rw [NativeRustcX64.reg, hm4.regs .rdx _ hrdx4]; rfl
  have hr124' : reg st4.data .r12 = BitVec.ofNat 64 (2 * row + 1) := by
    rw [NativeRustcX64.reg, hm4.regs .r12 _ hr124]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (stkEnv st3.data).regs .rax = BitVec.ofNat 64 (2 * row) from
      (hk3 .rax (by simp)).trans hrax2', BitVec.ofNat_add]
  -- The second reduction.
  have hF4 : F st4.data.dmem := fun a h1 h2 h3 ↦ (hmem4' a).trans (hF3 a h1 h2 h3)
  have htot4 := fun i (hi : i < 65) ↦ (htot3 i hi).congr (d' := st4.data.dmem) fun _ _ _ _ ↦ hmem4' _
  -- The second bounds check.
  by_cases h1 : 2 * row + 1 < nG
  swap
  · have hsM4 : Mapped st4.data.dmem sp 512 := fun x hx ↦ by rw [hmem4']; exact hsM3 x hx
    refine (chk1_stop hp st4 hpc4 hr124' (by omega) hrax4' (wordAt_congr (fun y hy ↦ ?_) hnG)
      (by omega) (by rw [hrsp4]; exact fun x hx ↦ hsM4 x (by omega))
      (by rw [hrsp4]; unfold NoWrap at hsN ⊢; omega) (fun x hx ↦ ?_) hgvN
      ?_ (by rw [hrsp4]; exact hsN8)).mono fun _ h ↦ .inl h
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hb := not_inRange_of_apart hbnw hgvN (hin0 h0).apGv (j := 16 + y) (by omega)
      exact hF4 _ hb (hgv32' _ (by omega)) (hgv16' _ (by omega))
    · have hb := not_inRange_of_apart hbnw hgvN (hin0 h0).apGv hx
      rw [hF4 _ hb (hgv32' _ hx) (hgv16' _ hx)]
      exact hgvM x hx
    · rw [hrsp4]
      intro x hx
      have hb := not_inRange_of_apart hbnw hsN8 hsb8 hx
      rw [hmem4', hout3' _ hb]
      exact hkept2 _ (hsM8 x hx)
  have hin1' : RedIn st4.data sb box buf gv gp (2 * row + 1) (gs (2 * row + 1)) :=
    (hin1 h1).congr hrsp4 (fun a ha hs ↦ hF4 a ha (hnot32 a ha hs) (hnot16 a ha hs))
      (mapped_of_totAt htot4) (fun x hx ↦ by rw [hmem4']; exact hsM3 x (by omega))
  have hcur4 : WordAt st4.data.dmem (reg st4.data .rsp + 16#64) 8 buf.toNat := by
    rw [hrsp4]
    refine wordAt_congr (fun y hy ↦ ?_) hbuf
    have h1 : ¬ InRange buf 3640 (sp + 16#64 + BitVec.ofNat 64 y) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact not_inRange_of_apart hbnw hsN hsb (by omega)
    have h2 : ¬ InRange (sp + 32#64) 8 (sp + 16#64 + BitVec.ofNat 64 y) := by
      unfold InRange
      bv_omega
    rw [hmem4', hout3' _ h1, hmem2' _ h2]
  have hr15' : reg st4.data .r15 = box := by
    rw [hreg4 .r15 (by decide) (by decide) (by decide) (by decide), hk3 .r15 (by simp),
      hreg2 .r15 (by decide) (by decide) (by decide) (by decide) (by decide), hr15]
  have hr13' : reg st4.data .r13 = buf + BitVec.ofNat 64 (56 * 65) := by
    rw [hreg4 .r13 (by decide) (by decide) (by decide) (by decide), hk3 .r13 (by simp), hr132']
  refine (red1_loop hp st4 hpc4 hin1' hr15' hr124' hrax4' hrdx4' hcur4 hr13' htot4).bind
    fun st5 ⟨hdf5, hpc5, hcur5, hk5, htot5, hout5⟩ ↦ ?_
  -- `b134`: the next task against the claim's end.
  have hrsp5 : reg st5.data .rsp = sp := (hk5 .rsp (by simp)).trans hrsp4
  have hF5 : F st5.data.dmem := fun a h1 h2 h3 ↦
    (hout5 a h1 (by rw [hrsp4]; exact h3)).trans (hF4 a h1 h2 h3)
  have hsM5 : Mapped st5.data.dmem sp 512 := fun x hx ↦ by
    by_cases hc : 16 ≤ x ∧ x < 24
    · have := hcur5.1 (x - 16) (by omega)
      rwa [hrsp4, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (x - 16) = x by omega] at this
    · have h16 : ¬ InRange (reg st4.data .rsp + 16#64) 8 (sp + BitVec.ofNat 64 x) := by
        rw [hrsp4]
        unfold InRange
        bv_omega
      rw [hout5 _ (not_inRange_of_apart hbnw hsN hsb hx) h16, hmem4']
      exact hsM3 x hx
  have hwf5 := stkEnv_wf (m := st5.data) (by rw [hrsp5]; exact hsM5) (by rw [hrsp5]; exact hsN)
  have hb5 : (stkEnv st5.data).base 0 = sp := by simp [Env.base, Env.ofMachine, hrsp5]
  have hl5 : ∀ {o x : Nat}, 40 ≤ o → o + 8 ≤ 512 → WordAt m.dmem (sp + BitVec.ofNat 64 o) 8 x →
      (stkEnv st5.data).load 0 o 8 = BitVec.ofNat 64 x := by
    intro o x ho hl hw
    rw [load_eq_wordOf, hb5]
    exact congrArg (BitVec.ofNat 64) (hstkw ho hl hF5 hw).2
  have hl480 : (stkEnv st5.data).load 0 480 8 = next := by
    rw [hl5 (by norm_num) (by norm_num) hnext, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl248 : (stkEnv st5.data).load 0 248 8 = stop := by
    rw [hl5 (by norm_num) (by norm_num) hstop, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl240 : (stkEnv st5.data).load 0 240 8 = fc := by
    rw [hl5 (by norm_num) (by norm_num) hfc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl464 : (stkEnv st5.data).load 0 464 8 = BitVec.ofNat 64 (wordOf m.dmem (sp + 464#64) 8) := by
    rw [load_eq_wordOf, hb5]
    congr 1
    refine ProverAsm.Runtime.wordOf_congr fun y hy ↦ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨h1, h2, h3⟩ := hout3 (o := 464) (y := y) (by norm_num) (by omega)
    exact hF5 _ h1 h2 h3
  obtain ⟨hx6, hmem6, hrdi6, hr126, hr136, hk6⟩ := rd134_out
  refine exec_at_ro (b134_at hp) rd134.run hwf5 (fun _ h ↦ by rw [hx6] at h; cases h) hpc5
    (stkEnv_match st5.data) fun st6 hm6 hpc6 ↦ .done _ (.inr ⟨(ProverX64V3Clmul.Runtime.df_of_match (stkEnv_match st5.data) hm6).trans
      (hdf5.trans ((ProverX64V3Clmul.Runtime.df_of_match (stkEnv_match st3.data) hm4).trans
        (hdf3.trans ((ProverX64V3Clmul.Runtime.df_of_match hm2 hm2').trans
          (ProverX64V3Clmul.Runtime.df_of_match (stkEnv_match m) hm1))))), ?_, ?_, ?_, ?_, fun r hr ↦ ?_, ?_, ?_, ?_, ?_⟩)
  all_goals obtain ⟨hmem6', hreg6'⟩ := stk_after hwf5 hm6 hmem6
  -- On to the next task's `b44`, or to the return after the claim's last.
  · rw [hx6] at hpc6
    by_cases hns : next = stop
    · simp only [hns, ↓reduceIte]
      refine (pc_cond_false hpc6 ?_).trans (by rw [Nat.add_assoc, b134_next])
      simp only [SBool.eval, CmpOp.apply, Sym.eval, hl480, hl248, hns]
      simp
    · simp only [hns, ↓reduceIte]
      rw [← label_46_eq hp]
      refine pc_cond_true hpc6 ?_
      simp only [SBool.eval, CmpOp.apply, Sym.eval, hl480, hl248]
      simp [hns]
  · rw [NativeRustcX64.reg, hm6.regs .rdi _ hrdi6]; exact hl480
  · rw [NativeRustcX64.reg, hm6.regs .r13 _ hr136]; exact hl240
  · rw [NativeRustcX64.reg, hm6.regs .r12 _ hr126]; exact hl464
  -- RSP, RBP and R15 kept.
  · have hr' : r ≠ .rdi ∧ r ≠ .r12 ∧ r ≠ .r13 ∧ r ≠ .rax ∧ r ≠ .rdx ∧ r ≠ .r14 ∧ r ≠ .rcx ∧
        r ≠ .r13 ∧ r ∈ [Reg64.rax, .rcx, .rsp, .rbp, .r12, .r13, .r14, .r15] ∧
        r ∈ [Reg64.rax, .rsp, .rbp, .r13, .r15] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h8, h9⟩ := hr'
    rw [hreg6' r (hk6 r (mem_allRegs r) h1 h2 h3), hk5 r h8, hreg4 r h4 h5 h2 h6, hk3 r h9,
      hreg2 r h4 h7 h5 h1 h3]
  · have hr144' : reg st4.data .r14 = sp + 3816#64 := by
      rw [NativeRustcX64.reg, hm4.regs .r14 _ hr144]
      show (stkEnv st3.data).base 0 + BitVec.ofInt 64 3816 = sp + 3816#64
      rw [show (stkEnv st3.data).base 0 = sp by simp [Env.base, Env.ofMachine, hrsp3]]
      rfl
    rw [hreg6' .r14 (hk6 .r14 (mem_allRegs _) (by decide) (by decide) (by decide)),
      hk5 .r14 (by simp), hr144']
  · exact fun i hi t ht ↦ wordAt_congr (fun _ _ ↦ hmem6' _) (htot5 i hi t ht)
  · intro a h1 h2 h3
    exact (hmem6' a).trans (hF5 a h1 h2 h3)
  -- Mapped bytes stay mapped: the totals', the stack's, and the rest kept.
  · intro a ha
    rw [hmem6' a]
    by_cases h1 : InRange buf 3640 a
    · have e : a = buf + BitVec.ofNat 64 (a - buf).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [e]
      exact mapped_of_totAt htot5 _ h1
    by_cases h2 : InRange sp 512 a
    · have e : a = sp + BitVec.ofNat 64 (a - sp).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [e]
      exact hsM5 _ h2
    have h3 : ¬ InRange (sp + 32#64) 8 a := fun h ↦ h2 (by unfold InRange at h ⊢; bv_omega)
    have h4 : ¬ InRange (sp + 16#64) 8 a := fun h ↦ h2 (by unfold InRange at h ⊢; bv_omega)
    rw [hF5 a h1 h3 h4]
    exact ha

end

end ProverX64V3Clmul.KeccakGkr.Skip
