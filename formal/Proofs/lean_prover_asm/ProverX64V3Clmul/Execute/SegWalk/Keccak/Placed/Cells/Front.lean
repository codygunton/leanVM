module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Back
import ProverAsm.Runtime.X64.AllocStop

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's cells: the front half

The cuts' facts from the entry to the cells' loop and the walks between them:

- `QE` at the entry (6768), `QN1` after the first `next` (6788), `QM1` after `malloc(16)`
  (6793), `QN q j` before the `next` that stores cell `j` (6795 for `j = 0`, then 6813), `QL q j`
  back from that `next` (6813);
- `entry_run`: from the entry to the cells' end (`Goal`), given the run from `QN q 0` on;
- the impossible leaves: the flags' place bit (6826), the first cell's error or empty range
  (10534, 7535): `base < 2^28`, so the first `next` yields the cell `base`;
- `freshT`: a cut's new region, a temporary block of the state;
- `pwW`, `ptrF`: a word of a call leaf's state, a frame pointer's value.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.RowKit
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.Execute.WalkMem.Callee (shuntNextLabel)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (known_of_wordAt toNat_ofNat_of_wordAt)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host]

/-- **At the entry** (6768): `free`'s GOT slot (ghost 28), RCX the base (40), the word `2c` at
`1320` (41), the flags' `u32` at `1080` with the place bit set (42). -/
def QE (q : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 28 = gotAddr "free" ∧ (g 40).toNat = q.base ∧ (g 41).toNat = 2 * q.cc.val ∧
    (g 42).toNat % 2 = 1 ∧ q.St [] d

/-- **Back from the first `next`** (6788): the cell `base`, the iterator at `1`. -/
def QN1 (q : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 28 = gotAddr "free" ∧ (g 40).toNat = q.base ∧ u32v (g 44) = 1 ∧ u32v (g 45) = q.base ∧
    g 46 = ones ∧ g 48 = BitVec.ofNat 64 (1 + 256 ^ 4 * placedCells q.cc) ∧ q.St [] d

/-- **Back from `malloc(16)`** (6793): the cells' block (ghost 47) null or a temporary block. -/
def QM1 (q : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 28 = gotAddr "free" ∧ (g 40).toNat = q.base ∧ u32v (g 45) = q.base ∧ g 46 = ones ∧
    g 48 = BitVec.ofNat 64 (1 + 256 ^ 4 * placedCells q.cc) ∧
    ((g 47 = 0 ∧ q.St [] d ∧ Host.refuses) ∨ (g 47 ≠ 0 ∧ q.St [(g 47, 16)] d))

/-- **Before the `next` that stores cell `j`** (`p1` for `j = 0`, `loopCut j` after): the cells
`0` to `j - 1` stored, the cell `base + j` in EDX (ghost 45), the residual `Ok`, the iterator at
`j + 1`. -/
def QN (q : PC) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 28 = gotAddr "free" ∧ g 47 ≠ 0 ∧ (g 40).toNat = q.base ∧ CellsG q j g ∧
    u32v (g 45) = q.base + j ∧ q.base + j < maxCells ∧ j < placedCells q.cc ∧ g 46 = ones ∧
    g 48 = BitVec.ofNat 64 (j + 1 + 256 ^ 4 * placedCells q.cc) ∧ q.St [(g 47, 16)] d

/-- **Back from the `next` with `j` cells stored** (6813): the next cell (`QN q j`), the range
done, or past `MAX_CELLS` with the residual the error (`NewErrAt`, tag `6`), its blocks added. -/
def QL (q : PC) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (u32v (g 44) = 1 ∧ QN q j g d) ∨
    (g 28 = gotAddr "free" ∧ g 47 ≠ 0 ∧ CellsG q j g ∧ q.base + j ≤ maxCells ∧
      placedCells q.cc = j ∧ u32v (g 44) ≠ 1 ∧ g 46 = ones ∧ q.St [(g 47, 16)] d) ∨
    (g 28 = gotAddr "free" ∧ g 47 ≠ 0 ∧ maxCells < q.base + placedCells q.cc ∧
      u32v (g 44) ≠ 1 ∧ ∃ eb f, NewErrAt d.dmem (q.r.c.R + 528#64) f q.r.c.pc eb ∧
        WordAt d.dmem (q.r.c.R + 552#64) 4 6 ∧ q.St ((g 47, 16) :: eb) d)

end

/-! ## The entry -/

public section

variable [Host] {ρ : RunCfg} {k : Nat} {q : PC}

open RC

/-- The entry's ghosts: `free`'s GOT slot, the base, `2c`, the flags' `u32`. -/
def xE (q : PC) (w42 : Nat) (j : Nat) : BitVec 64 :=
  if j = 28 then gotAddr "free" else if j = 40 then reg q.r.m .rcx
  else if j = 41 then BitVec.ofNat 64 (2 * q.cc.val) else if j = 42 then BitVec.ofNat 64 w42
  else 0

/-- **The piece's entry is at `entry`** with `QE`. -/
theorem entry_at (K : KOk ρ k q) {w42 : Nat} (h1080 : WordAt q.r.m.dmem (q.r.c.R + 1080#64) 4 w42)
    (hbit : w42 % 2 = 1) (hrcx : (reg q.r.m .rcx).toNat = q.base)
    (hcap : WordAt q.r.m.dmem (q.r.c.R + 1808#64) 8 (2 ^ 60 - 1)) (S0 : q.St [] q.r.m) :
    q.r.At k entry (QE q) (q.r.gE (xE q w42)) ⟨q.r.m, Host.addrOf (k + 6768)⟩ := by
  have P := K.loc
  have g28 : q.r.gE (xE q w42) 28 = gotAddr "free" := by simp [RC.gE, xE]
  have g40 : q.r.gE (xE q w42) 40 = reg q.r.m .rcx := by simp [RC.gE, xE]
  have g41 : q.r.gE (xE q w42) 41 = BitVec.ofNat 64 (2 * q.cc.val) := by simp [RC.gE, xE]
  have g42 : q.r.gE (xE q w42) 42 = BitVec.ofNat 64 w42 := by simp [RC.gE, xE]
  have hcc : 2 * q.cc.val < 2 ^ 64 := lt64 (by have := q.cc.isLt; omega)
  have h42 : w42 < 2 ^ 64 := by
    have := ProverX64V3Clmul.Trace.wordOf_lt' q.r.m.dmem (q.r.c.R + 1080#64) 4
    rw [h1080.2] at this; exact Nat.lt_of_lt_of_le this (by decide)
  have hrs : entry.rs = rs0 ++ [(28, 8)] := rfl
  have hb0 := (RC.base_gh (k := k) hrs (RC.gE_gh P (xE q w42)) (d := q.r.m)).1
  refine entryF_at P (xE q w42) (by simp [xE]) (fun p hp ↦ ?_) (fun w hw j hj ↦ ?_) hcap
    ⟨g28, by rw [g40]; exact hrcx, by rw [g41]; exact toNat_ofNat_lt hcc,
      by rw [g42, toNat_ofNat_lt h42]; exact hbit, S0⟩
  · simp only [List.mem_singleton] at hp
    subst hp
    exact g40.symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · show q.r.m.dmem.get? ((entry.envAt k (q.r.gE (xE q w42)) q.r.m).base 0 +
        BitVec.ofNat 64 (1328 + j)) = _
      rw [hb0]
      exact known_of_wordAt (FrameAddress.frameW (o := 1320) K.w1320)
        (by show (q.r.gE (xE q w42) 41).toNat = _; rw [g41]; exact toNat_ofNat_lt hcc) j hj
    · show q.r.m.dmem.get? ((entry.envAt k (q.r.gE (xE q w42)) q.r.m).base 0 +
        BitVec.ofNat 64 (1088 + j)) = _
      rw [hb0]
      exact known_of_wordAt (FrameAddress.frameW (o := 1080) h1080)
        (by show (q.r.gE (xE q w42) 42).toNat = _; rw [g42]; exact toNat_ofNat_lt h42) j hj

end

/-! ## Ghosts and words at a call of `next` -/

public section

/-- `next`'s results at `1936(%rsp)` name none of the ghosts below `54` but EAX, EDX, the
residual's first word and the iterator's. -/
theorem exN : ∀ x < 54, x ≠ 44 → x ≠ 45 → x ≠ 46 → x ≠ 48 →
    (exOf resN resML).contains x = false := by decide

/-- `next`'s results at `1872(%rsp)`, likewise. -/
theorem exN1 : ∀ x < 54, x ≠ 44 → x ≠ 45 → x ≠ 46 → x ≠ 48 →
    (exOf resN (resMN 1872)).contains x = false := by decide

/-- `malloc`'s result in ghost `j`, none of the others. -/
theorem exM {j x : Nat} (h : x ≠ j) : (exOf [(.rax, j)] []).contains x = false := by
  simp [exOf, h]

theorem σC_lookup {j x : Nat} (h : x ≠ 50 + j) : (σC j).lookup x = none := by
  have hb : (x == 50 + j) = false := beq_false_of_ne h
  simp only [σC, List.lookup, hb]

/-- Eight bytes holding `x + 2^32 y`, `x < 2^32`: `x` in the low four, `y` in the high four. -/
theorem wordAt_split {d : DataMem} {a : BitVec 64} {x y : Nat} (h : WordAt d a 8 (x + 256 ^ 4 * y))
    (hx : x < 256 ^ 4) : WordAt d a 4 x ∧ WordAt d (a + 4#64) 4 y := by
  have e := h.2
  rw [show (8 : Nat) = 4 + 4 from rfl, CellsKit.wordOf_add] at e
  have h1 := ProverX64V3Clmul.Trace.wordOf_lt' d a 4
  rw [p2564] at e h1 hx
  have e' : wordOf d a 4 = x ∧ wordOf d (a + BitVec.ofNat 64 4) 4 = y := by omega
  refine ⟨⟨fun i hi ↦ h.1 i (by omega), e'.1⟩, ⟨fun i hi ↦ ?_, e'.2⟩⟩
  have := h.1 (4 + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- A truncation to 32 bits keeps the low `u32`. -/
theorem trunc_toNat (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat = x.toNat % 2 ^ 32 := by
  show ((x.setWidth 32).setWidth 64).toNat = _
  simp only [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

theorem ones_toNat : ones.toNat = 2 ^ 64 - 1 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
  rfl

theorem fa (R : BitVec 64) (o d : Nat) :
    R + BitVec.ofNat 64 (o + d) = R + BitVec.ofNat 64 o + BitVec.ofNat 64 d := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

end

/-! ## The runs -/

public section

variable [Host] {ρ : RunCfg} {k : Nat} {q : PC}

open RC

/-- `At` with other facts at the same state. -/
theorem At.withP {r : RC} {B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k B Q g st) (h : Q' g st.data) :
    r.At k B Q' g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, ⟨hA.p.1, hA.p.2.1, h⟩⟩

/-- **The `next` that stores cell `j`**: from a cut `A` with the cells' block (`p1` or
`loopCut j`) under `QN q j`, a call leaf of `next` with the iterator at `1936(%rsp)`, cell `j`
stored, to `loopCut (j + 1)` with `QL q (j + 1)`, or a stop entry. -/
theorem step_next (K : KOk ρ k q) {A : Cut2} (hrs : A.rs = rs0 ++ [(28, 8), (47, 16)])
    (hr15A : A.S.reg .r15 = some (.var 15)) {j : Nat} (hj : j < 3) {g : Nat → BitVec 64}
    {st : MachineState} (hA : q.r.At k A (QN q j) g st) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call shuntNextLabel 6813))
    (hck : callChk (σC j) resN resML A (loopCut (j + 1)) 5 S limB (climN 1936)
      [(.rdi, .ptr 0 1944), (.r15, .var 15)]
      (itPW 1936 ++ [⟨0, 1960, 8, .var 48⟩, baseW, resW]) = true) :
    Eventually ρ.tr (fun st2 ↦
      q.r.At k (loopCut (j + 1)) (QL q (j + 1))
        (gC (σC j) resN resML (A.envAt k g st.data) st2.data) st2 ∨ ρ.Stp st2) st1 := by
  obtain ⟨hg, -, h28, h47, h40, hcells, h45, hlt, hjn, h46, h48, S0⟩ := hA.p
  set E := A.envAt k g st.data with hE
  have hb0 : E.base 0 = q.r.c.R - 8#64 := (RC.base_gh (k := k) hrs hg).1
  have hmc : maxCells = 2 ^ 28 := rfl
  have hn3 := placedCells_le q.cc
  have l64 : ∀ x : BitVec 64, x.toNat < 256 ^ 8 := fun x ↦ x.isLt
  -- the iterator's and the frame's words at the call
  have hrdi : reg st1.data .rdi = q.r.c.R + BitVec.ofNat 64 1936 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ (pre_reg (v := .ptr 0 1944) hck (by simp))]
    exact (ptrF hb0 1936 1944 rfl)
  have w0 := pwW hrs hA hm hck (o := 1936) (v := .ptr 0 136) (by decide) (l64 _)
  rw [(ptrF hb0 128 136 rfl)] at w0
  have w8 := pwW hrs hA hm hck (o := 1944) (v := .ptr 0 1404) (by decide) (l64 _)
  rw [(ptrF hb0 1396 1404 rfl), (fa _ 1936 8 : q.r.c.R + BitVec.ofNat 64 1944 = _)] at w8
  have w24 := pwW hrs hA hm hck (o := 1960) (v := .ptr 0 536) (by decide) (l64 _)
  rw [(ptrF hb0 528 536 rfl), (fa _ 1936 24 : q.r.c.R + BitVec.ofNat 64 1960 = _)] at w24
  have w16 := pwW hrs hA hm hck (o := 1952) (v := .var 48) (by decide) (l64 _)
  have e48 : (Sym.eval E (.var 48)).toNat = (j + 1) + 256 ^ 4 * placedCells q.cc := by
    show (g 48).toNat = _
    rw [h48, toNat_ofNat_lt (lt64 (by rw [p2564]; omega))]
  rw [e48] at w16
  obtain ⟨wj, wn⟩ := wordAt_split w16 (by rw [p2564]; omega)
  rw [(fa _ 1936 16 : q.r.c.R + BitVec.ofNat 64 1952 = _)] at wj
  have ewn : q.r.c.R + BitVec.ofNat 64 1936 + 16#64 + 4#64 =
      q.r.c.R + BitVec.ofNat 64 1936 + 20#64 := by
    rw [BitVec.add_assoc (q.r.c.R + BitVec.ofNat 64 1936) 16#64 4#64]; rfl
  rw [(fa _ 1936 16 : q.r.c.R + BitVec.ofNat 64 1952 = _), ewn] at wn
  have wb : WordAt st1.data.dmem (q.r.c.R + BitVec.ofNat 64 1396) 4 q.base := by
    have e : ((Sym.un .trunc .W32 (.var 40)).eval E).toNat = q.base := by
      show (UnOp.apply .trunc .W32 (g 40)).toNat = _
      rw [trunc_toNat, h40, Nat.mod_eq_of_lt (by have := K.baseLt; omega)]
    have h := pwW hrs hA hm hck (o := 1396) (n := 4) (v := .un .trunc .W32 (.var 40))
      (by decide) (by rw [e]; have := K.baseLt; omega)
    rwa [e] at h
  have wr := pwW hrs hA hm hck (o := 528) (v := .var 46) (by decide) (l64 _)
  rw [show (Sym.eval E (.var 46)).toNat = 2 ^ 64 - 1 by show (g 46).toNat = _; rw [h46]; exact ones_toNat] at wr
  refine next_call (q := q) K.placed K.op K.readsOff K.under.hin.room K.callees.shuntNext K.loc (A := A)
    (B := loopCut (j + 1)) (more := [(47, 16)]) hrs hr15A hA h28
    (fun p hp ↦ by rw [List.mem_singleton.1 hp]; exact List.mem_singleton_self _)
    (h4_47 hrs hg (List.mem_singleton_self _)) S0 hm hpc rfl hck (fun x hx ↦ hx)
    (pre_reg hck (by simp)) (by decide) rfl rfl rfl rfl rfl (by decide) (by decide) hrdi w0 w8
    wj wn w24 wb wr fun st2 hN ↦ ?_
  set g2 := gC (σC j) resN resML E st2.data with hg2
  have keep2 : ∀ x < 54, x ≠ 44 → x ≠ 45 → x ≠ 46 → x ≠ 48 → x ≠ 50 + j → g2 x = g x :=
    fun x hx a b c d e ↦ gC_keepM (σC_lookup e) (exN x hx a b c d)
  have k28 : g2 28 = gotAddr "free" :=
    (keep2 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)).trans h28
  have e47 : g2 47 = g 47 :=
    keep2 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  have k47 : g2 47 ≠ 0 := by rw [e47]; exact h47
  have k40 : (g2 40).toNat = q.base := by
    rw [keep2 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)]
    exact h40
  have kc : CellsG q (j + 1) g2 := by
    intro i hi
    rcases Nat.lt_or_ge i j with hij | hij
    · rw [keep2 (50 + i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hcells i hij
    · obtain rfl : i = j := by omega
      have e : g2 (50 + i) = (sv (σC i) (50 + i)).eval E :=
        gC_gok _ _ _ _ _ _ (exN (50 + i) (by omega) (by omega) (by omega) (by omega) (by omega))
      rw [e]
      simp only [sv, σC, List.lookup, beq_self_eq_true, Option.getD_some]
      exact (u32v_trunc (g 45)).trans h45
  rcases hN with ⟨hle, h44', h46', -, S2⟩ | ⟨hlt', hb28, h44', h45', h46', h48', S2⟩ |
    ⟨hlt', hge, h44', eb, f, hNE, h6, S2⟩
  · exact .inr (.inl ⟨k28, k47, kc, by omega, by omega, by rw [h44']; decide, h46',
      by rw [e47]; exact S2⟩)
  · exact .inl ⟨h44', k28, k47, k40, kc, h45', by rw [hmc]; exact hb28, hlt', h46', h48',
      by rw [e47]; exact S2⟩
  · exact .inr (.inr ⟨k28, k47, by rw [hmc]; omega, by rw [h44']; decide, eb, f, hNE, h6,
      by rw [e47]; exact S2⟩)

/-- The residual's test, `Ok` niche. -/
abbrev c46n : SBool := (SBool.cmp .eq .W64 (.var 46) (.lit 18446744073709551615)).not

/-- `next`'s test, a cell. -/
abbrev c44n : SBool := (SBool.cmp .eq .W32 (.var 44) (.lit 1)).not

theorem c46n_eval {env : Env} : c46n.eval env = !decide (env.vars 46 = ones) := by
  rw [eval_notB, c46_eval]

theorem c44n_eval {env : Env} : c44n.eval env = !decide (u32v (env.vars 44) = 1) := by
  rw [eval_notB, c44_eval]

/-- **From `loopCut j`** (6813, back from the `next` with `j` cells stored): the residual's error
to `free` of the cells' block (10546), the range done to the prior words' size (7535), or the
next cell. -/
theorem loop_run (K : KOk ρ k q) {j : Nat} {S0 S1 : SState}
    (hw : run code jt [7535, 6813, 10546] (loopCut j).i (loopCut j).S = some
      [⟨[(c46n, true), (c44n, true)], S0, .at 10546⟩, ⟨[(c46n, false), (c44n, true)], S0, .at 7535⟩,
        ⟨[(c44n, false)], S1, .call shuntNextLabel 6813⟩])
    (hle : chkLe j S0 = true) (hlc : placedCells q.cc = j → chkLc j S0 = true)
    (hln : j < placedCells q.cc → chkLn j S1 = true)
    (hC : placedCells q.cc = j → ∀ g st, q.r.At k (c2 j) (QC q) g st →
      Eventually ρ.tr (Goal ρ k q) st)
    (hN : j < placedCells q.cc → ∀ g st, q.r.At k (loopCut (j + 1)) (QL q (j + 1)) g st →
      Eventually ρ.tr (Goal ρ k q) st)
    {g : Nat → BitVec 64} {st : MachineState} (hA : q.r.At k (loopCut j) (QL q j) g st) :
    Eventually ρ.tr (Goal ρ k q) st := by
  obtain ⟨hg, -, hQ⟩ := hA.p
  have hrs : (loopCut j).rs = rs0 ++ [(28, 8), (47, 16)] := rfl
  have hb0 := (RC.base_gh (k := k) hrs hg (d := st.data)).1
  have l64 : ∀ x : BitVec 64, x.toNat < 256 ^ 8 := fun x ↦ x.isLt
  -- the residual's words in the cut
  have m46 : (⟨0, 536, 8, .var 46⟩ : Write) ∈ (loopCut j).words := by
    simp [loopCut, mkCutB, mkCutF, mkCut, resW]
  have m55 : (⟨0, 544, 8, .var 55⟩ : Write) ∈ (loopCut j).words := by
    simp [loopCut, mkCutB, mkCutF, mkCut, resWs]
  have m57 : (⟨0, 560, 8, .var 57⟩ : Write) ∈ (loopCut j).words := by
    simp [loopCut, mkCutB, mkCutF, mkCut, resWs]
  have w46 := cutWord (o := 528) hrs hA m46 rfl (l64 _)
  have w55 := cutWord (o := 536) hrs hA m55 rfl (l64 _)
  have w57 := cutWord (o := 552) hrs hA m57 rfl (l64 _)
  -- the error's ghosts, and its first word not the `Ok` niche
  have herr : ∀ {eb : List Region} {f : Nat → Option UInt8},
      NewErrAt st.data.dmem (q.r.c.R + 528#64) f q.r.c.pc eb →
      WordAt st.data.dmem (q.r.c.R + 552#64) 4 6 → ErrG g eb ∧ g 46 ≠ ones := fun hNE h6 ↦ by
    have hG := errG_of_new hNE h6 w46 w55 w57
    exact ⟨hG, ne_ones hG.1⟩
  have hcut : (loopCut j).In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g := by
    rcases hQ with ⟨-, h28, -, -, -, -, -, -, -, -, S1⟩ | ⟨h28, -, -, -, -, -, -, S1⟩ | ⟨h28, -, -, -, eb, f, -, -, S1⟩ <;>
      exact K.cut47 rfl ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩ hg h28 List.mem_cons_self S1
  refine K.under.walk hA hcut hw ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · -- the residual's error: `free` of the cells' block
    obtain ⟨hm, ⟨h1, h2, -⟩, hpc⟩ := hl
    dsimp only at h1 h2
    rw [c46n_eval] at h1
    rw [c44n_eval] at h2
    have n46 : g 46 ≠ ones := by simp at h1; exact h1
    rcases hQ with ⟨-, -, -, -, -, -, -, -, h46, -, -⟩ | ⟨-, -, -, -, -, -, h46, -⟩ |
      ⟨h28, h47, hgt, -, eb, f, hNE, h6, S1⟩
    · exact absurd h46 n46
    · exact absurd h46 n46
    obtain ⟨hrsp, hr15⟩ := nextChk_regs hle
    obtain ⟨-, hwl⟩ := nextChk_lim hle
    have S2 := St_leaf K.op hrs rfl hA S1 (h4_47 hrs hg List.mem_cons_self) hm hwl
      (fun x hx ↦ hx) hrsp hr15
    exact fr_run K (nextM0 hA hm hpc hle (fresh2_none le_rfl) (alias_nil rfl)
      ⟨h28, h47, hgt, eb, (herr hNE h6).1, S2⟩)
  · -- the range done: the prior words' size
    obtain ⟨hm, ⟨h1, h2, -⟩, hpc⟩ := hl
    dsimp only at h1 h2
    rw [c46n_eval] at h1
    rw [c44n_eval] at h2
    have e46 : g 46 = ones := by simp at h1; exact h1
    have n44 : u32v (g 44) ≠ 1 := by simp at h2; exact h2
    rcases hQ with ⟨h44, -⟩ | ⟨h28, h47, hcells, hle', hnj, -, -, S1⟩ |
      ⟨-, -, -, -, eb, f, hNE, h6, -⟩
    · exact absurd h44 n44
    swap
    · exact absurd e46 (herr hNE h6).2
    have hck := hlc hnj
    obtain ⟨hrsp, hr15⟩ := nextChk_regs hck
    obtain ⟨-, hwl⟩ := nextChk_lim hck
    have S2 := St_leaf K.op hrs rfl hA S1 (h4_47 hrs hg List.mem_cons_self) hm hwl
      (fun x hx ↦ hx) hrsp hr15
    refine hC hnj _ _ (nextM0 hA hm hpc hck (fresh2_none le_rfl) (alias_nil rfl)
      ⟨h28, h47, by rw [hnj]; exact hle', by rw [hnj]; exact hcells, S2⟩)
  · -- the next cell
    obtain ⟨hm, ⟨h2, -⟩, hpc⟩ := hl
    dsimp only at h2
    rw [c44n_eval] at h2
    have e44 : u32v (g 44) = 1 := by simp at h2; exact h2
    rcases hQ with ⟨-, hQN⟩ | ⟨-, -, -, -, -, n44, -, -⟩ | ⟨-, -, -, n44, -⟩
    rotate_left
    · exact absurd e44 n44
    · exact absurd e44 n44
    have hjn : j < placedCells q.cc := hQN.2.2.2.2.2.2.1
    have hj : j < 3 := by have := placedCells_le q.cc; omega
    exact (step_next K hrs rfl hj (At.withP hA hQN) hm hpc (hln hjn)).bindR fun st2 h ↦
      h.elim (hN hjn _ _) fun h ↦ .done _ (.inr (.inr h))

/-! ## The front -/

/-- **From `p1`** (6795): the `next` that stores cell `0`, then the loop. -/
theorem p1_run (K : KOk ρ k q)
    (hN : ∀ g st, q.r.At k (loopCut 1) (QL q 1) g st → Eventually ρ.tr (Goal ρ k q) st)
    {g : Nat → BitVec 64} {st : MachineState} (hA : q.r.At k p1 (QN q 0) g st) :
    Eventually ρ.tr (Goal ρ k q) st := by
  have hQ := hA.p.2.2
  refine K.under.walk hA (K.cut47 rfl (by decide) hA.p.1 hQ.1 List.mem_cons_self hQ.2.2.2.2.2.2.2.2.2) wP1 ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  exact (step_next K (A := p1) rfl rfl (by decide) hA hm hpc chk_p1).bindR fun st2 h ↦
    h.elim (hN _ _) fun h ↦ .done _ (.inr (.inr h))

/-- **From `mret1`** (6793): `handle_error` on null (10701), else the cells' block (6795). -/
theorem m1_run (K : KOk ρ k q)
    (hP : ∀ g st, q.r.At k p1 (QN q 0) g st → Eventually ρ.tr (Goal ρ k q) st)
    {g : Nat → BitVec 64} {st : MachineState} (hA : q.r.At k mret1 (QM1 q) g st) :
    Eventually ρ.tr (Goal ρ k q) st := by
  obtain ⟨hg, -, h28, h40, h45, h46, h48, hcase⟩ := hA.p
  have hrs : mret1.rs = rs0 ++ [(28, 8)] := rfl
  obtain ⟨hrsp, hr15⟩ := nextChk_regs chk_m1
  obtain ⟨-, hwl⟩ := nextChk_lim chk_m1
  refine K.under.walk hA (K.cut hrs (by decide) hg h28 fun _ h ↦ by cases h) wM1 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨hm, ⟨hc, -⟩, hpc⟩ := hl
    dsimp only at hc
    rw [null_eval] at hc
    have h47 : g 47 = 0 := of_decide_eq_true hc
    exact stop_goal K hrs hA hm hrsp hpc fun m hmap hnw hs ↦
      stop_alloc K.under.ok K.under.code allocErr10701_walk hmap hnw hs (ProverAsm.Runtime.cause_of_null hcase h47)
  · obtain ⟨hm, ⟨hc, -⟩, hpc⟩ := hl
    dsimp only at hc
    rw [null_eval] at hc
    have h47 : g 47 ≠ 0 := by simp at hc; exact hc
    rcases hcase with ⟨h0, -⟩ | ⟨-, S1⟩
    · exact absurd h0 h47
    have S2 := St_leaf K.op hrs rfl hA S1 (h4_none hrs hg) hm hwl limF_sub hrsp hr15
    have hn := placedCells_le q.cc
    exact hP _ _ (nextM0 hA hm hpc chk_m1
      (freshT K.loc (B := p1) (more := [(28, 8)]) rfl (by show (2 : Nat) ∈ [2, 3]; decide)
        (by show (4 : Nat) ∈ ((List.range 2).map (3 + ·)).filter (fun j ↦ !([3] : List Nat).contains j)
            decide) hg S2
        (List.mem_singleton_self _) fun x hx ↦ .inl ⟨List.mem_singleton.1 hx, h28⟩)
      (alias_nil rfl)
      ⟨h28, h47, h40, fun i hi ↦ absurd hi (Nat.not_lt_zero _), h45,
        by have := K.baseLt; show q.base + 0 < 2 ^ 28; omega, by omega, h46,
        by rw [h48, Nat.zero_add], S2⟩)

/-- **From `n1`** (6788, back from the first `next`): the cell `base`, so `malloc(16)`; the
residual's error (10534) and the empty range (7535) are dead. -/
theorem n1_run (K : KOk ρ k q)
    (hM : ∀ g st, q.r.At k mret1 (QM1 q) g st → Eventually ρ.tr (Goal ρ k q) st)
    {g : Nat → BitVec 64} {st : MachineState} (hA : q.r.At k n1 (QN1 q) g st) :
    Eventually ρ.tr (Goal ρ k q) st := by
  obtain ⟨hg, -, h28, h40, h44, h45, h46, h48, S0⟩ := hA.p
  have hrs : n1.rs = rs0 ++ [(28, 8)] := rfl
  refine K.under.walk hA (K.cut hrs (by decide) hg h28 fun _ h ↦ by cases h) wN1 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨-, ⟨-, h2, -⟩, -⟩ := hl
    dsimp only at h2
    rw [c44n_eval] at h2
    exact absurd h44 (by simp at h2; exact h2)
  · obtain ⟨-, ⟨-, h2, -⟩, -⟩ := hl
    dsimp only at h2
    rw [c44n_eval] at h2
    exact absurd h44 (by simp at h2; exact h2)
  obtain ⟨hm, -, hpc⟩ := hl
  have hrdi : (reg st1.data .rdi).toNat = 16 := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi _ (pre_reg (v := .lit 16) chk_n1 (by simp))]
    rfl
  refine (malloc_call (q := q) K.placed K.readsOff K.under.hin.room K.op K.callees.budget K.loc (A := n1) (B := mret1) (more := [])
    rfl rfl hA h28 (fun _ h ↦ by cases h) (h4_none hrs hg) S0 hm hpc rfl chk_n1 limF_sub
    (pre_reg chk_n1 (by simp)) rfl (by decide) hrdi (Q' := QM1 q) fun st2 h ↦ ?_).bindR
    fun st2 h ↦ h.elim (hM _ _) fun h ↦ .done _ (.inr (.inr h))
  have keep : ∀ x, x ≠ 47 → gC [] [(.rax, 47)] [] (n1.envAt k g st.data) st2.data x = g x :=
    fun x hx ↦ gC_keepM rfl (exM hx)
  refine ⟨by rw [keep 28 (by decide)]; exact h28, by rw [keep 40 (by decide)]; exact h40,
    by rw [keep 45 (by decide)]; exact h45, by rw [keep 46 (by decide)]; exact h46,
    by rw [keep 48 (by decide)]; exact h48, ?_⟩
  rcases h with ⟨h0, S2⟩ | ⟨h0, S2⟩
  · exact .inl ⟨h0, S2⟩
  · exact .inr ⟨h0, S2⟩

/-- **From the entry** (6768): the flags' place bit set, so the first `next`. -/
theorem e_run (K : KOk ρ k q)
    (hN : ∀ g st, q.r.At k n1 (QN1 q) g st → Eventually ρ.tr (Goal ρ k q) st)
    {g : Nat → BitVec 64} {st : MachineState} (hA : q.r.At k entry (QE q) g st) :
    Eventually ρ.tr (Goal ρ k q) st := by
  obtain ⟨hg, -, h28, h40, h41, h42, S0⟩ := hA.p
  have hrs : entry.rs = rs0 ++ [(28, 8)] := rfl
  set E := entry.envAt k g st.data with hE
  have hb0 : E.base 0 = q.r.c.R - 8#64 := (RC.base_gh (k := k) hrs hg).1
  have hn := placedCells_le q.cc
  have hcc : 2 * q.cc.val < 256 := by have := q.cc.isLt; omega
  have l64 : ∀ x : BitVec 64, x.toNat < 256 ^ 8 := fun x ↦ x.isLt
  refine K.under.walk hA (K.cut hrs (by decide) hg h28 fun _ h ↦ by cases h) wE ⟨trivial, rfl, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨-, ⟨hc, -⟩, -⟩ := hl
    dsimp only at hc
    have e42 : E.vars 42 = BitVec.ofNat 64 (g 42).toNat := (BitVec.ofNat_toNat _ _).trans
      (BitVec.setWidth_eq _) |>.symm
    rw [bit0_evalK (g 42).isLt e42] at hc
    have : (g 42).toNat % 2 = 0 := by simp at hc; exact hc
    omega
  obtain ⟨hm, -, hpc⟩ := hl
  have hrdi : reg st1.data .rdi = q.r.c.R + BitVec.ofNat 64 1872 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ (pre_reg (v := .ptr 0 1880) chk_e (by simp))]
    exact (ptrF hb0 1872 1880 rfl)
  have w0 := pwW hrs hA hm chk_e (o := 1872) (v := .ptr 0 136) (by decide) (l64 _)
  rw [(ptrF hb0 128 136 rfl)] at w0
  have w8 := pwW hrs hA hm chk_e (o := 1880) (v := .ptr 0 1404) (by decide) (l64 _)
  rw [(ptrF hb0 1396 1404 rfl),
    (fa _ 1872 8 : q.r.c.R + BitVec.ofNat 64 1880 = _)] at w8
  have w24 := pwW hrs hA hm chk_e (o := 1896) (v := .ptr 0 536) (by decide) (l64 _)
  rw [(ptrF hb0 528 536 rfl),
    (fa _ 1872 24 : q.r.c.R + BitVec.ofNat 64 1896 = _)] at w24
  have wj : WordAt st1.data.dmem (q.r.c.R + BitVec.ofNat 64 1872 + 16#64) 4 0 := by
    have := pwW hrs hA hm chk_e (o := 1888) (n := 4) (v := .lit 0) (by decide)
      (by show (BitVec.ofNat 64 0).toNat < 256 ^ 4; decide)
    rwa [(fa _ 1872 16 : q.r.c.R + BitVec.ofNat 64 1888 = _)] at this
  have e41 : E.vars 41 = BitVec.ofNat 64 (2 * q.cc.val) :=
    BitVec.eq_of_toNat_eq (by rw [toNat_ofNat_lt (lt64 (by omega))]; exact h41)
  have enS : (nS.eval E).toNat = placedCells q.cc := by
    rw [nS_eval e41 hcc, placedCells_eq, toNat_ofNat_lt (lt64 (by omega))]
  have wn := pwW hrs hA hm chk_e (o := 1892) (n := 4) (v := nS) (by decide)
    (by rw [enS]; omega)
  rw [enS, (fa _ 1872 20 : q.r.c.R + BitVec.ofNat 64 1892 = _)] at wn
  have wb : WordAt st1.data.dmem (q.r.c.R + BitVec.ofNat 64 1396) 4 q.base := by
    have e : ((Sym.un .trunc .W32 (.var 40)).eval E).toNat = q.base := by
      show (UnOp.apply .trunc .W32 (g 40)).toNat = _
      rw [trunc_toNat, h40, Nat.mod_eq_of_lt (by have := K.baseLt; omega)]
    have h := pwW hrs hA hm chk_e (o := 1396) (n := 4) (v := .un .trunc .W32 (.var 40))
      (by decide) (by rw [e]; have := K.baseLt; omega)
    rwa [e] at h
  have wr := pwW hrs hA hm chk_e (o := 528) (v := .lit (2 ^ 64 - 1)) (by decide) (l64 _)
  rw [show ((Sym.lit (2 ^ 64 - 1)).eval E).toNat = 2 ^ 64 - 1 from
    toNat_ofNat_lt (Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos)] at wr
  refine (next_call (q := q) K.placed K.op K.readsOff K.under.hin.room K.callees.shuntNext K.loc (A := entry) (B := n1)
    (more := []) rfl rfl hA h28 (fun _ h ↦ by cases h) (h4_none hrs hg) S0 hm hpc rfl chk_e
    limF_sub (pre_reg chk_e (by simp)) (by decide) rfl rfl rfl rfl rfl (by decide) (by decide)
    hrdi w0 w8 wj wn w24 wb wr (Q' := QN1 q) fun st2 hN ↦ ?_).bindR
    fun st2 h ↦ h.elim (hN _ _) fun h ↦ .done _ (.inr (.inr h))
  have keep : ∀ x < 54, x ≠ 44 → x ≠ 45 → x ≠ 46 → x ≠ 48 →
      gC [] resN (resMN 1872) E st2.data x = g x := fun x hx a b c d ↦
    gC_keepM rfl (exN1 x hx a b c d)
  rcases hN with ⟨hle, -⟩ | ⟨-, -, h44, h45, h46, h48, S2⟩ | ⟨-, hge, -⟩
  · omega
  · refine ⟨by rw [keep 28 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h28,
      by rw [keep 40 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h40,
      h44, h45, h46, by rw [h48, Nat.zero_add], S2⟩
  · have := K.baseLt
    omega

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells
