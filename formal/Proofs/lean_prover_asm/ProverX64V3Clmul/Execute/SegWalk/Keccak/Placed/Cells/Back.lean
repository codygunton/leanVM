module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Goal
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Stop
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.CallM

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's cells: the walk's back half

The cuts' facts (`QX` at 10562, `QF` at 10546, `QC` at 7535, `QR` at 7550, `QD` at 7823) and the
walks from them to the cells' end (`Goal`): `errX_goal`, `done_goal`, `fr_run` (`free` of the
cells' block), `mret2_run` (the prior words' block, or `handle_error`), `c2_run` (the prior words'
size, `capacity_overflow` dead, `malloc(16 n)`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.RowKit
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **At 10562**, back from `free`: the error in the residual, its blocks the temporary ones. -/
def QX [Kraken.Labels] (q : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 28 = gotAddr "free" ∧ maxCells < q.base + placedCells q.cc ∧ ∃ eb, ErrG g eb ∧ q.St eb d

/-- **At 10546**, the residual an error: the cells' block and the error's. -/
def QF [Kraken.Labels] (q : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 28 = gotAddr "free" ∧ g 47 ≠ 0 ∧ maxCells < q.base + placedCells q.cc ∧
    ∃ eb, ErrG g eb ∧ q.St ((g 47, 16) :: eb) d

/-- **At 7535**, all `n` cells. -/
def QC [Kraken.Labels] (q : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 28 = gotAddr "free" ∧ g 47 ≠ 0 ∧ q.base + placedCells q.cc ≤ maxCells ∧
    CellsG q (placedCells q.cc) g ∧ q.St [(g 47, 16)] d

/-- **At 7550**, back from `malloc(16 n)`. -/
def QR [Kraken.Labels] (q : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 28 = gotAddr "free" ∧ g 47 ≠ 0 ∧ q.base + placedCells q.cc ≤ maxCells ∧
    CellsG q (placedCells q.cc) g ∧
    ((g 54 = 0 ∧ q.St [(g 47, 16)] d) ∨
      (g 54 ≠ 0 ∧ q.St [(g 47, 16), (g 54, 16 * placedCells q.cc)] d))

/-- **At 7823**, the prior words' block. -/
def QD [Kraken.Labels] (q : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 28 = gotAddr "free" ∧ g 47 ≠ 0 ∧ q.base + placedCells q.cc ≤ maxCells ∧
    CellsG q (placedCells q.cc) g ∧ g 54 ≠ 0 ∧
    q.St [(g 47, 16), (g 54, 16 * placedCells q.cc)] d

end

public section

/-! ## The walks' tests -/

variable [Kraken.Labels] {env : Env}

theorem c44_eval (j : Nat) :
    (SBool.cmp .eq .W32 (.var j) (.lit 1)).eval env = decide (u32v (env.vars j) = 1) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, Sym.low, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  rfl

theorem c46_eval :
    (SBool.cmp .eq .W64 (.var 46) (.lit 18446744073709551615)).eval env =
      decide (env.vars 46 = ones) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, Sym.low, Width.bits, BitVec.setWidth_eq]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]

theorem null_eval (j : Nat) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env =
      decide (env.vars j = 0) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, Sym.low, Width.bits,
    BitVec.setWidth_eq, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  rfl

omit [Kraken.Labels] in
theorem u32v_trunc (x : BitVec 64) : u32v (UnOp.apply .trunc .W32 x) = u32v x := by
  show (((x.setWidth 32).setWidth 64).setWidth 32).toNat = (x.setWidth 32).toNat
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (a := x.toNat % 2 ^ 32)
    (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)), Nat.mod_mod]

end

public section

variable [Host] {k : Nat} {q : PC}

omit [Host] in
theorem addr3 (R : BitVec 64) (x y z : Nat) :
    R + BitVec.ofNat 64 (x + y) + BitVec.ofNat 64 z = R + BitVec.ofNat 64 x + BitVec.ofNat 64 (y + z) := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]

/-- **The known words of a cut**, at its state. -/
theorem known {r : RC} {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k A Q g st) {w : Write} (hw : w ∈ A.words) :
    ∀ i < w.n, st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (A.envAt k g st.data)) i) :=
  fun i hi ↦ hA.m.known w hw i hi

/-- **At 10562 the cells end** at the error exit with `ErrOut`. -/
theorem errX_goal {g : Nat → BitVec 64} {st : MachineState}
    (hA : q.r.At k errCut (QX q) g st) : Goal k q st := by
  obtain ⟨hg, -, h28, hlt, eb, ⟨hcap, heb, htag⟩, σ1, h1, tb1, hk', M, -, -⟩ := hA.p
  set E := errCut.envAt k g st.data with hE
  have hrs : errCut.rs = rs0 ++ [(28, 8)] := rfl
  have hb0 : E.base 0 = q.r.c.R - 8#64 := (RC.base_gh (k := k) hrs hg).1
  have hv : ∀ j, E.vars j = g j := fun _ ↦ rfl
  have k8 : ∀ {o : Nat} {j : Nat}, (⟨0, o + 8, 8, .var j⟩ : Write) ∈ errCut.words →
      WordAt st.data.dmem (q.r.c.R + BitVec.ofNat 64 o) 8 (g j).toNat := fun hw ↦
    frame_word hb0 (g _).isLt fun i hi ↦ known hA hw i hi
  have w46 := k8 (o := 528) (j := 46) (by decide)
  have w55 := k8 (o := 536) (j := 55) (by decide)
  have w56 := k8 (o := 544) (j := 56) (by decide)
  have w57 := k8 (o := 552) (j := 57) (by decide)
  have hErr : ErrAt st.data.dmem (q.r.c.R + BitVec.ofNat 64 (errOff 10562)) eb := by
    refine ⟨(g 46).toNat, (g 55).toNat, 6, 0, 0, w46, hcap, ?_, ?_, fun h ↦ absurd h (by decide),
      fun _ h ↦ absurd h (by decide), ?_⟩
    · rw [show errOff 10562 = 528 from rfl, BitVec.add_assoc]; exact w55
    · rw [show errOff 10562 = 528 from rfl, BitVec.add_assoc]
      have := wordAt_low4 w57
      rwa [htag] at this
    · rw [heb]; simp
  have hreg : ∀ (r : Reg64) {j : Nat}, errCut.S.reg r = some (.var j) → reg st.data r = g j :=
    fun r _ hr ↦ hA.m.regs r _ hr
  have hR : ErrExitRegs q.r.c 10562 st.data := by
    refine ⟨by rw [hreg .rbx rfl]; exact w46, by rw [hreg .r14 rfl]; exact w55,
      by rw [hreg .r12 rfl]; exact w56, by rw [hreg .r13 rfl]; exact w57, fun i hi ↦ ?_⟩
    obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < 8 ∧ i = 8 * a + b := ⟨i / 8, i % 8, Nat.mod_lt _ (by decide),
      (Nat.div_add_mod i 8).symm⟩
    have ha : a < 9 := by omega
    have hc : (⟨0, 1544 + 8 * a, 8, .var (58 + a)⟩ : Write) ∈ errCut.words :=
      List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.2
          ⟨a, List.mem_range.2 ha, rfl⟩)))))
    have hs : (⟨0, 568 + 8 * a, 8, .var (58 + a)⟩ : Write) ∈ errCut.words :=
      List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2
          ⟨a, List.mem_range.2 ha, rfl⟩))))))
    have e1 := known hA hc b hb
    have e2 := known hA hs b hb
    dsimp only at e1 e2
    rw [hb0, show 1544 + 8 * a + b = (1536 + 8 * a) + 8 + b by omega, fr_addr, addr3] at e1
    rw [hb0, show 568 + 8 * a + b = (560 + 8 * a) + 8 + b by omega, fr_addr, addr3] at e2
    rw [e1, e2]
  have hE := errOut_of M hErr (tag := 6) (by
    rw [show errOff 10562 + 24 = 552 from rfl]
    have := wordAt_low4 w57
    rwa [htag] at this) hR
  exact .inr (.inl ⟨hlt, 10562, by simp, hA.pc, hE⟩)

/-! ## Helpers -/

omit [Host] in
/-- A register of a call leaf's arguments (`callChk`'s `pre`). -/
theorem pre_reg {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {A B : Cut2} {p : Nat} {S : SState} {lim clim : List (Nat × Nat × Nat)}
    {pre : List (Reg64 × Sym)} {pw : List Write}
    (h : callChk σ res resM A B p S lim clim pre pw = true) {r : Reg64} {v : Sym}
    (hr : (r, v) ∈ pre) : S.reg r = some v := by
  simp only [callChk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨-, hp⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  have := List.all_eq_true.mp hp _ hr
  simpa using this

omit [Host] in
/-- A word of a call leaf's state (`callChk`'s `pw`). -/
theorem pw_ok {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {A B : Cut2} {p : Nat} {S : SState} {lim clim : List (Nat × Nat × Nat)}
    {pre : List (Reg64 × Sym)} {pw : List Write}
    (h : callChk σ res resM A B p S lim clim pre pw = true) {w : Write} (hw : w ∈ pw) :
    wordOk [] [] A.toCut A.toCut S w = true := by
  simp only [callChk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, hp⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact List.all_eq_true.mp hp _ hw

omit [Host] in
/-- The writes of a leaf checked by `nextChk`. -/
theorem nextChk_lim {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : nextChk σ A B p S lim = true) :
    edgeOk2 σ A B p S lim = true ∧ writesWithin S lim = true := by
  simp only [nextChk, Bool.and_eq_true] at h
  refine ⟨h.1.1.1.1, ?_⟩
  have h1 := h.1.1.1.1
  simp only [edgeOk2, Bool.and_eq_true] at h1
  exact h1.1.1.2

theorem gOf_nil {env : Env} : gOf [] env = env.vars := rfl

theorem gC_nil {env : Env} {d : MachineData} : gC [] [] [] env d = env.vars := rfl

/-- **A cut's frame word**, region `0` at `o + 8`, in memory. -/
theorem cutWord {r : RC} {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rs0 ++ more)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k A Q g st) {o off n : Nat} {v : Sym} (hw : ⟨0, off, n, v⟩ ∈ A.words)
    (hoff : off = o + 8) (hx : (v.eval (A.envAt k g st.data)).toNat < 256 ^ n) :
    WordAt st.data.dmem (r.c.R + BitVec.ofNat 64 o) n (v.eval (A.envAt k g st.data)).toNat := by
  subst hoff
  exact frame_word (RC.base_gh (k := k) hrs hA.p.1).1 hx fun i hi ↦ known hA hw i hi

/-! ## At 7823 -/

omit [Host] in
theorem done_dirty (n : Nat) (hn : n = 2 ∨ n = 3) (o m : Nat) (ho : o = 848 ∧ m = 200 ∨ o = 1320 ∧ m = 8) :
    (done n).dirty.all (fun x ↦ x.1 != 0 || decide (x.2.2 ≤ o + 8) ||
      decide (o + 8 + m ≤ x.2.1)) = true ∧
    (done n).dirty.all (fun x ↦ x.1 == 0 || decide (x.2.2 ≤ sizeAt (done n).toCut x.1)) = true := by
  rcases hn with rfl | rfl <;> rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- **At 7823 the cells end** with `AtCells`. -/
theorem done_goal (K : KOk k q) {g : Nat → BitVec 64} {st : MachineState}
    (hA : q.r.At k (done (placedCells q.cc)) (QD q) g st) : Goal k q st := by
  obtain ⟨hg, -, -, -, hle, hcells, -, σ1, h1, tb1, hk', M, -, -⟩ := hA.p
  have hn23 := placedCells_le q.cc
  have hn : placedCells q.cc = 2 ∨ placedCells q.cc = 3 := by omega
  set E := (done (placedCells q.cc)).envAt k g st.data with hE
  have hrs : (done (placedCells q.cc)).rs =
      rs0 ++ [(28, 8), (47, 16), (54, 16 * placedCells q.cc)] := rfl
  have hreg := RC.regions_gh (k := k) hrs hg (d := st.data)
  have hb4 : E.base 4 = g 47 := Env.base_eq (by rw [hreg]; rfl)
  have hb5 : E.base 5 = g 54 := Env.base_eq (by rw [hreg]; rfl)
  have hwds : ∀ w ∈ [(⟨0, 104, 8, .ptr 4 0⟩ : Write), ⟨0, 120, 8, .lit 4⟩, ⟨0, 152, 8, .ptr 5 0⟩,
      ⟨0, 480, 8, .lit (placedCells q.cc)⟩], w ∈ (done (placedCells q.cc)).words := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self)))))
  have e4 : (Sym.ptr 4 0).eval E = g 47 := by
    show E.base 4 + BitVec.ofInt 64 0 = _; rw [hb4]; exact BitVec.add_zero _
  have e5 : (Sym.ptr 5 0).eval E = g 54 := by
    show E.base 5 + BitVec.ofInt 64 0 = _; rw [hb5]; exact BitVec.add_zero _
  have l64 : ∀ x : BitVec 64, x.toNat < 256 ^ 8 := fun x ↦ x.isLt
  have wcp := cutWord (o := 96) hrs hA (hwds ⟨0, 104, 8, .ptr 4 0⟩ (by simp)) rfl (l64 _)
  have wcap := cutWord (o := 112) hrs hA (hwds ⟨0, 120, 8, .lit 4⟩ (by simp)) rfl (l64 _)
  have wpp := cutWord (o := 144) hrs hA (hwds ⟨0, 152, 8, .ptr 5 0⟩ (by simp)) rfl (l64 _)
  have wn := cutWord (o := 472) hrs hA (hwds ⟨0, 480, 8, .lit (placedCells q.cc)⟩ (by simp))
    rfl (l64 _)
  rw [e4] at wcp
  rw [e5] at wpp
  have hnt : (BitVec.ofNat 64 (placedCells q.cc)).toNat = placedCells q.cc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hn23.2 (by decide))]
  -- the cells in their block
  have hCW : CellsW q.cc q.base (g 47) st.data.dmem := by
    intro j hj
    have hw : (⟨4, 4 * j, 4, .var (50 + j)⟩ : Write) ∈ (done (placedCells q.cc)).words :=
      List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))))))
    have := wordAt_of_bytes_mod (a := g 47 + BitVec.ofNat 64 (4 * j)) (x := g (50 + j))
      (n := 4) fun i hi ↦ by
        have := known hA hw i hi
        rwa [hb4, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    rw [show (g (50 + j)).toNat % 256 ^ 4 = u32v (g (50 + j)) by
      rw [u32v, BitVec.toNat_setWidth]; rfl, hcells j hj] at this
    exact this
  -- the lanes and the placed byte, as at the entry
  have hro : 0 ∉ (done (placedCells q.cc)).ro := by
    show (0 : Nat) ∉ [2, 3]; decide
  obtain ⟨hdL, hdzL⟩ := done_dirty _ hn 848 200 (.inl ⟨rfl, rfl⟩)
  obtain ⟨hdP, hdzP⟩ := done_dirty _ hn 1320 8 (.inr ⟨rfl, rfl⟩)
  have kL := frame_kept K.loc hrs hA (o := 848) (n := 200) (by decide) hro hdL hdzL
  have kP := frame_kept K.loc hrs hA (o := 1320) (n := 8) (by decide) hro hdP hdzP
  have hLanes : LanesW q.r.c st.data.dmem (keccakF1600 q.lanes) := fun i hi ↦
    (K.lanesW i hi).of_agree fun b hb ↦ by
      have := kL (8 * i + b) (by omega)
      rwa [← addr3] at this
  have h1320 : WordAt st.data.dmem (q.r.c.R + 1320#64) 8 (2 * q.cc.val) :=
    K.w1320.of_agree fun b hb ↦ kP b hb
  have hrbp : (reg st.data .rbp).toNat = placedCells q.cc := by
    show (st.data.regs.get64 .rbp).toNat = _
    rw [hA.m.regs .rbp _ rfl]
    exact hnt
  refine .inl ⟨hA.pc, hle, σ1, h1, tb1, hk', g 47, g 54, M,
    ⟨wcp, wcap, wpp, by
      rw [show (Sym.lit (placedCells q.cc)).eval E = BitVec.ofNat 64 (placedCells q.cc) from rfl,
        hnt] at wn
      exact wn⟩, hCW, hrbp, hLanes, h1320, K.room, hle⟩

/-! ## At 10546 -/

/-- **From 10546**: `free` of the cells' block, to the error exit. -/
theorem fr_run (K : KOk k q) {g : Nat → BitVec 64} {st : MachineState}
    (hA : q.r.At k frCut (QF q) g st) : Eventually (step1 Host.exe) (Goal k q) st := by
  obtain ⟨-, -, h28, h47, hlt, eb, hErr, S0⟩ := hA.p
  refine At2.walk K.placed hA wF ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  refine (free_call (q := q) K.op K.callees.free K.loc (A := frCut) (B := errCut) (more := [])
    rfl rfl hA h28 rfl h47 S0 hm hpc rfl chk_f (fun x hx ↦ hx)
    (pre_reg chk_f (by simp)) (pre_reg chk_f (by simp)) rfl (Q' := QX q)
    fun st2 S2 ↦ ?_).mono fun st2 h ↦ ?_
  · rw [gC_nil]
    exact ⟨h28, hlt, eb, hErr, S2⟩
  · rcases h with h | h
    · exact errX_goal h
    · exact .inr (.inr h)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells
