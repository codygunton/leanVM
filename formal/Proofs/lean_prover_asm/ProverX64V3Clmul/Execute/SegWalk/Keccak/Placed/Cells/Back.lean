module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.RowW
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Cert
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Goal
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Stop
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.CallM
import ProverAsm.Runtime.X64.AllocStop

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
def QX [Host] (q : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 28 = gotAddr "free" ∧ maxCells < q.base + placedCells q.cc ∧ ∃ eb, ErrG g eb ∧ q.St eb d

/-- **At 10546**, the residual an error: the cells' block and the error's. -/
def QF [Host] (q : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 28 = gotAddr "free" ∧ g 47 ≠ 0 ∧ maxCells < q.base + placedCells q.cc ∧
    ∃ eb, ErrG g eb ∧ q.St ((g 47, 16) :: eb) d

/-- **At 7535**, all `n` cells. -/
def QC [Host] (q : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 28 = gotAddr "free" ∧ g 47 ≠ 0 ∧ q.base + placedCells q.cc ≤ maxCells ∧
    CellsG q (placedCells q.cc) g ∧ q.St [(g 47, 16)] d

/-- **At 7550**, back from `malloc(16 n)`. -/
def QR [Host] (q : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 28 = gotAddr "free" ∧ g 47 ≠ 0 ∧ q.base + placedCells q.cc ≤ maxCells ∧
    CellsG q (placedCells q.cc) g ∧
    ((g 54 = 0 ∧ q.St [(g 47, 16)] d ∧ Host.refuses) ∨
      (g 54 ≠ 0 ∧ q.St [(g 47, 16), (g 54, 16 * placedCells q.cc)] d))

/-- **At 7823**, the prior words' block. -/
def QD [Host] (q : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 28 = gotAddr "free" ∧ g 47 ≠ 0 ∧ q.base + placedCells q.cc ≤ maxCells ∧
    CellsG q (placedCells q.cc) g ∧ g 54 ≠ 0 ∧
    q.St [(g 47, 16), (g 54, 16 * placedCells q.cc)] d

end

public section

/-! ## The walks' tests -/

variable [Host] {env : Env}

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

omit [Host] in
theorem u32v_trunc (x : BitVec 64) : u32v (UnOp.apply .trunc .W32 x) = u32v x := by
  show (((x.setWidth 32).setWidth 64).setWidth 32).toNat = (x.setWidth 32).toNat
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (a := x.toNat % 2 ^ 32)
    (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)), Nat.mod_mod]

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {q : PC}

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
    (hA : q.r.At k errCut (QX q) g st) : Goal ρ k q st := by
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
  refine ⟨h.1.1.1.1.1.1, ?_⟩
  have h1 := h.1.1.1.1.1.1
  simp only [edgeOk2, Bool.and_eq_true] at h1
  exact h1.1.1.2

omit [Host] in
/-- A leaf checked by `nextChk`: RSP `R`, R15 kept. -/
theorem nextChk_regs {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : nextChk σ A B p S lim = true) :
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r15 = some (.var 15) := by
  simp only [nextChk, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.2, h.2⟩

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

omit [Host] in
theorem done_dirtyR (n : Nat) (hn : n = 2 ∨ n = 3) :
    (done n).dirty.all (fun x ↦ x.1 != 0 || decide (x.2.2 ≤ 1792 + 8) ||
      decide (1792 + 8 + 8 ≤ x.2.1)) = true ∧
    (done n).dirty.all (fun x ↦ x.1 != 0 || decide (x.2.2 ≤ 2112 + 8) ||
      decide (2112 + 8 + 120 ≤ x.2.1)) = true := by
  rcases hn with rfl | rfl <;> decide

/-- **At 7823 the cells end** with `AtCells`. -/
theorem done_goal (K : KOk ρ k q) {g : Nat → BitVec 64} {st : MachineState}
    (hA : q.r.At k (done (placedCells q.cc)) (QD q) g st) : Goal ρ k q st := by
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
  obtain ⟨hdF, hdC⟩ := done_dirtyR _ hn
  have kF := frame_kept K.loc hrs hA (o := 1792) (n := 8) (by decide) hro hdF hdzP
  have kC := frame_kept K.loc hrs hA (o := 2112) (n := 120) (by decide) hro hdC hdzP
  have hRow : RowW q.r.c st.data.dmem q.w :=
    ⟨K.rowW.len, K.rowW.cnts.agree fun o h1 h2 ↦ by
      have := kC (o - 2112) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 2112 + (o - 2112) = o by omega] at this,
      K.rowW.fill.of_agree fun b hb ↦ kF b hb⟩
  have hrbp : (reg st.data .rbp).toNat = placedCells q.cc := by
    show (st.data.regs.get64 .rbp).toNat = _
    rw [hA.m.regs .rbp _ rfl]
    exact hnt
  refine .inl ⟨hA.pc, hle, σ1, h1, tb1, hk', g 47, g 54, M,
    ⟨wcp, wcap, wpp, by
      rw [show (Sym.lit (placedCells q.cc)).eval E = BitVec.ofNat 64 (placedCells q.cc) from rfl,
        hnt] at wn
      exact wn⟩, hCW, hrbp, hLanes, h1320, K.room, hle, hRow⟩

/-- **A cut of the cells' walk is within the run's bytes**: `free`'s GOT slot, which it reads only, and temporary blocks. -/
theorem KOk.cut (K : KOk ρ k q) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rs0 ++ (28, 8) :: more) (hro : 2 ∈ B.ro ∧ 3 ∈ B.ro)
    {g : Nat → BitVec 64} (hg : q.r.Gh g) (h28 : g 28 = gotAddr "free") {d : MachineData}
    (hm : ∀ p ∈ more, ∃ T, (g p.1, p.2) ∈ T ∧ q.St T d) : B.In (ρ.Rd d.dmem) (ρ.Wr d.dmem) g := by
  refine RC.cut_ro K.under.ok K.under.hin hrs hro.1 hg fun j p hp i hi ↦ ?_
  match j with
  | 0 =>
    obtain rfl : (28, 8) = p := by simpa using hp
    dsimp only at hi ⊢
    rw [h28]
    exact ⟨K.under.ok.got _ "free" free_mem (by decide) _ (inRange_off0 hi), fun h ↦ absurd hro.2 h⟩
  | j + 1 =>
    obtain ⟨T, hT, σ1, h1, tb1, hk', M, -, -⟩ := hm p (List.mem_of_getElem? (by simpa using hp))
    exact (M.has_temp (M.under K.placed K.readsOff K.under.hin.room) hT i hi).imp_right fun h _ ↦ h

/-- `KOk.cut` where the only temporary block is the cells'. -/
theorem KOk.cut47 (K : KOk ρ k q) {B : Cut2} (hrs : B.rs = rs0 ++ [(28, 8), (47, 16)]) (hro : 2 ∈ B.ro ∧ 3 ∈ B.ro)
    {g : Nat → BitVec 64} (hg : q.r.Gh g) (h28 : g 28 = gotAddr "free") {d : MachineData} {T : List Region} (hT : (g 47, 16) ∈ T) (S : q.St T d) :
    B.In (ρ.Rd d.dmem) (ρ.Wr d.dmem) g :=
  K.cut hrs hro hg h28 fun p hp ↦ by rw [List.mem_singleton.1 hp]; exact ⟨T, hT, S⟩

/-! ## At 10546 -/

/-- **From 10546**: `free` of the cells' block, to the error exit. -/
theorem fr_run (K : KOk ρ k q) {g : Nat → BitVec 64} {st : MachineState}
    (hA : q.r.At k frCut (QF q) g st) : Eventually ρ.tr (Goal ρ k q) st := by
  obtain ⟨hg, -, h28, h47, hlt, eb, hErr, S0⟩ := hA.p
  refine K.under.walk hA (K.cut47 rfl (by decide) hg h28 List.mem_cons_self S0) wF ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  refine (free_call (q := q) K.placed K.readsOff K.under.hin.room K.op K.callees.budget K.loc (A := frCut) (B := errCut) (more := [])
    rfl rfl hA h28 rfl h47 S0 hm hpc rfl chk_f (fun x hx ↦ hx)
    (pre_reg chk_f (by simp)) (pre_reg chk_f (by simp)) rfl (Q' := QX q)
    fun st2 S2 ↦ ?_).monoR fun st2 h ↦ ?_
  · rw [gC_nil]
    exact ⟨h28, hlt, eb, hErr, S2⟩
  · rcases h with h | h
    · exact errX_goal h
    · exact .inr (.inr h)


end

/-! ## Values and words -/

public section

variable [Host]

/-- **A frame pointer's value**: region `0`'s `o + 8`, the frame from `R - 8`. -/
theorem ptrF {E : Env} {R : BitVec 64} (hb0 : E.base 0 = R - 8#64) (o : Nat) (i : Int)
    (hi : i = ((o + 8 : Nat) : Int)) : (Sym.ptr 0 i).eval E = R + BitVec.ofNat 64 o := by
  subst hi
  show E.base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
  rw [hb0, BitVec.ofInt_natCast, FrameAddress.sub8_add _ _ (by omega), Nat.add_sub_cancel]

theorem eval_not' {env : Env} (b : SBool) : (SBool.not b).eval env = !(b.eval env) := rfl

omit [Host] in
/-- A value below `2^64` is its own `toNat` through `BitVec.ofNat 64`. -/
theorem toNat_ofNat_lt {v : Nat} (h : v < 2 ^ 64) : (BitVec.ofNat 64 v).toNat = v := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

omit [Host] in
theorem lt64 {v : Nat} (h : v < 2 ^ 40) : v < 2 ^ 64 := Nat.lt_of_lt_of_le h (by decide)

omit [Host] in
theorem p2564 : (256 : Nat) ^ 4 = 4294967296 := rfl

omit [Host] in
/-- `ones` is not a word below `2^63`. -/
theorem ne_ones {x : BitVec 64} (h : x.toNat < 2 ^ 63) : x ≠ ones := fun he ↦ by
  rw [he] at h
  exact absurd h (by decide)

omit [Host] in
/-- Two words at the same bytes are equal. -/
theorem wordAt_uniq {d : DataMem} {a : BitVec 64} {n v v' : Nat} (h : WordAt d a n v)
    (h' : WordAt d a n v') : v = v' := h.2.symm.trans h'.2

omit [Host] in
/-- **The error's ghosts** from the error `ExecError::new` wrote at `528` and the cut's words. -/
theorem errG_of_new {d : DataMem} {R : BitVec 64} {f : Nat → Option UInt8} {pc : Nat}
    {eb : List Region} (hN : NewErrAt d (R + 528#64) f pc eb) (h6 : WordAt d (R + 552#64) 4 6)
    {g : Nat → BitVec 64} (w46 : WordAt d (R + 528#64) 8 (g 46).toNat)
    (w55 : WordAt d (R + 536#64) 8 (g 55).toNat) (w57 : WordAt d (R + 552#64) 8 (g 57).toNat) :
    ErrG g eb := by
  obtain ⟨cap, ptr, hcap, hlt, hptr, hcase, -, -⟩ := hN
  have e46 : cap = (g 46).toNat := wordAt_uniq hcap w46
  have e55 : ptr = (g 55).toNat := by
    rw [BitVec.add_assoc, show (528#64 : BitVec 64) + 8#64 = 536#64 from rfl] at hptr
    exact wordAt_uniq hptr w55
  subst e46 e55
  refine ⟨hlt, ?_, ?_⟩
  · rcases hcase with ⟨h0, rfl⟩ | ⟨h0, rfl⟩
    · simp [h0]
    · simp [h0]
  · exact (wordAt_uniq h6 (wordAt_low4 w57)).symm

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {q : PC}

open RC

/-- **A word of a call leaf's state** (`callChk`'s `pw`, region `0` at `o + 8`) in memory. -/
theorem pwW {A B : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rs0 ++ more)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : q.r.At k A Q g st) {S : SState} {d1 : MachineData}
    (hm : Match (A.envAt k g st.data) S d1) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {p : Nat} {lim clim : List (Nat × Nat × Nat)}
    {pre : List (Reg64 × Sym)} {pw : List Write}
    (hck : callChk σ res resM A B p S lim clim pre pw = true) {o n : Nat} {v : Sym}
    (hw : (⟨0, o + 8, n, v⟩ : Write) ∈ pw) (hx : (v.eval (A.envAt k g st.data)).toNat < 256 ^ n) :
    WordAt d1.dmem (q.r.c.R + BitVec.ofNat 64 o) n (v.eval (A.envAt k g st.data)).toNat :=
  frame_word (RC.base_gh (k := k) hrs hA.p.1).1 hx fun i hi ↦ pw_bytes hm (pw_ok hck hw) i hi

/-- **A temporary block apart from a runtime GOT slot**: its bytes are the piece's entry's outer
memory or unmapped then, the slot's neither. -/
theorem T_apart_got (P : q.r.Loc) {T : List Region} {d : MachineData} (S : q.St T d)
    {b : Region} (hb : b ∈ T) {l : Label} (hl : l ∈ runtimeSyms) :
    Apart b.1 b.2 (gotAddr l) 8 := by
  obtain ⟨σ1, h1, tb1, hk', M, -, hTb⟩ := S
  obtain ⟨hmap, hnw, hpos⟩ := M.mapped b (mem_L_of_T hb)
  obtain ⟨hgw, hgnw, -, -, hgO⟩ := gotF_facts P hl
  refine apart_of_bytes (x := b) (b := (gotAddr l, 8)) hnw hgnw hpos (Nat.succ_pos 7)
    fun p hp hq ↦ ?_
  obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_toNat hgnw).1 hq).1 ((inRange_toNat hgnw).1 hq).2
  rcases hTb b hb _ hp with hO | hU
  · exact hgO i hi hO
  · exact not_isNone_of_isSome (hgw.1 i hi) hU

/-- **A cut's new region, a temporary block of the state** (`RC.fresh2_at`): `more` the earlier
regions past the GOT slot, `free`'s GOT slot or other temporary blocks. -/
theorem freshT (P : q.r.Loc) {B : Cut2} {more : List (Nat × Nat)} {j len : Nat}
    (hrs : B.rs = rs0 ++ more ++ [(j, len)]) (h2ro : 2 ∈ B.ro)
    (hborn : (3 + more.length) ∈ B.born) {g' : Nat → BitVec 64} (hg : q.r.Gh g')
    {T : List Region} {d : MachineData} (S : q.St T d) (hT : (g' j, len) ∈ T)
    (hM : ∀ x ∈ more, (x = (28, 8) ∧ g' 28 = gotAddr "free") ∨ Apart (g' j) len (g' x.1) x.2) :
    Fresh2 q.r.m d q.r.O B g' (3 + more.length) := by
  have S' := S
  obtain ⟨σ1, h1, tb1, hk', M, -, hTb⟩ := S'
  obtain ⟨hmap, hnw, -⟩ := M.mapped _ (mem_L_of_T hT)
  refine RC.fresh2_at hrs h2ro hg hmap hnw (M.off.frame _ (mem_L_of_T hT))
    (M.off.seg _ (mem_L_of_T hT) _ List.mem_cons_self)
    (fun _ ↦ T_apart_got P S hT malloc_mem) (fun x hx ↦ ?_) (fun h ↦ absurd hborn h)
    fun _ i hi ↦ (hTb _ hT _ (inRange_off0 hi)).imp_right Option.isNone_iff_eq_none.mp
  rcases hM x hx with ⟨rfl, h28⟩ | h
  · show Apart (g' j) len (g' 28) 8
    rw [h28]
    exact T_apart_got P S hT free_mem
  · exact h

end


public section

variable [Host] {ρ : RunCfg} {k : Nat} {q : PC}

/-! ## Leaf helpers -/

/-- **A leaf at a cut**, no new ghost: `nextM` with the cut's ghosts. -/
theorem nextM0 {r : RC} {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : r.At k A Q g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {p : Nat} {lim : List (Nat × Nat × Nat)} (hck : nextChk [] A B p S lim = true)
    (hfr : Fresh2 r.m st'.data r.O B g p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k g st'.data) =
      (B.envAt k g st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hQ : Q' g st'.data) : r.At k B Q' g st' :=
  nextM hA hm hpc hck hfr hal hQ

omit [Host] in
/-- A cut without aliases. -/
theorem alias_nil [Kraken.Labels] {B : Cut2} (h : B.aliases = []) {P : Sym × Nat × Int → Prop} :
    ∀ q ∈ B.aliases, P q := fun _ hq ↦ by rw [h] at hq; cases hq

omit [Host] in
theorem eval_notB [Host] {env : Env} (b : SBool) :
    (SBool.not b).eval env = !(b.eval env) := rfl

/-- **Region `4` of a cut with the cells' block** (`(28, 8)` then `(47, 16)` past the base
regions): the block of `T`. -/
theorem h4_47 {r : RC} {A : Cut2} {more : List (Nat × Nat)}
    (hrs : A.rs = rs0 ++ (28, 8) :: (47, 16) :: more) {g : Nat → BitVec 64} (hg : r.Gh g)
    {d : MachineData} {T : List Region} (hT : (g 47, 16) ∈ T) :
    ∀ b n, (A.envAt k g d).regions[4]? = some (b, n) → (b, n) ∈ T ∧ n = 16 := by
  intro b n h
  rw [RC.regions_gh (k := k) hrs hg] at h
  simp only [List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨hT, rfl⟩

/-- **A cut's regions past `3`, none**: region `4` absent. -/
theorem h4_none {r : RC} {A : Cut2} (hrs : A.rs = rs0 ++ [(28, 8)]) {g : Nat → BitVec 64}
    (hg : r.Gh g) {d : MachineData} {T : List Region} :
    ∀ b n, (A.envAt k g d).regions[4]? = some (b, n) → (b, n) ∈ T ∧ n = 16 := by
  intro b n h
  rw [RC.regions_gh (k := k) hrs hg] at h
  simp at h

/-- **A stop leaf** at directive `i` (RSP `R`): the stop's `Eventually` there is the cells'
end's. -/
theorem stop_goal (K : KOk ρ k q) {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rs0 ++ more)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : q.r.At k A Q g st) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) (hrsp : S.reg .rsp = some (.ptr 0 8)) {i : Nat}
    (hpc : st1.pc = Host.addrOf (k + i))
    (hstop : ∀ m : MachineData, Mapped m.dmem (rspOf m - 8#64) 8 → NoWrap (rspOf m - 8#64) 8 →
      (∀ q, InRange (rspOf m - 8#64) 8 q → ρ.Stk q) → Eventually ρ.tr ρ.Stp ⟨m, Host.addrOf (k + i)⟩) :
    Eventually ρ.tr (Goal ρ k q) st1 := by
  obtain ⟨d1, pc1⟩ := st1
  change pc1 = _ at hpc
  subst hpc
  exact (RC.stop_at K.under.hin hA (RC.env_gh (k := k) hrs hA.p.1).1 hm hrsp hstop).monoR
    fun _ h ↦ .inr (.inr h)

/-! ## At 7550 -/

/-- **From 7550**: the prior words' block to 7823, or `handle_error` on null (10709). -/
theorem mret2_run (K : KOk ρ k q) {n : Nat} (hn : n = placedCells q.cc) {S0 : SState}
    (hw : run code jt [10709, 7823] (mret2 n).i (mret2 n).S = some
      [⟨[((SBool.cmp .eq .W64 (.bin .and .W64 (.var 54) (.var 54)) (.lit 0)).not, true)], S0,
          .at 7823⟩,
        ⟨[((SBool.cmp .eq .W64 (.bin .and .W64 (.var 54) (.var 54)) (.lit 0)).not, false)], S0,
          .at 10709⟩])
    (hck : chkR n S0 = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : q.r.At k (mret2 n) (QR q) g st) : Eventually ρ.tr (Goal ρ k q) st := by
  subst hn
  obtain ⟨hg, -, h28, h47, hle, hcells, hcase⟩ := hA.p
  have hrs : (mret2 (placedCells q.cc)).rs = rs0 ++ [(28, 8), (47, 16)] := rfl
  obtain ⟨hrsp, hr15⟩ := nextChk_regs hck
  obtain ⟨-, hwl⟩ := nextChk_lim hck
  have hcut : (mret2 (placedCells q.cc)).In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g :=
    hcase.elim (fun h ↦ K.cut47 rfl ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩ hg h28 List.mem_cons_self h.2.1) fun h ↦ K.cut47 rfl ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩ hg h28 List.mem_cons_self h.2
  refine K.under.walk hA hcut hw ⟨trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨hm, ⟨hc, -⟩, hpc⟩ := hl
    rw [eval_notB, null_eval] at hc
    have h54 : g 54 ≠ 0 := by simp at hc; exact hc
    rcases hcase with ⟨h0, -⟩ | ⟨-, S1⟩
    · exact absurd h0 h54
    have S2 := St_leaf K.op hrs rfl hA S1 (h4_47 hrs hg List.mem_cons_self) hm hwl
      (fun x hx ↦ hx) hrsp hr15
    have S3 := S2
    obtain ⟨σ1, h1, tb1, hk', M, -, -⟩ := S3
    have hap : Apart (g 54) (16 * placedCells q.cc) (g 47) 16 :=
      ((List.pairwise_cons.1 M.tempsDisj.2).1 _ List.mem_cons_self).symm
    have hro : 2 ∈ (done (placedCells q.cc)).ro := List.mem_cons_self
    have hborn : 3 + [(28, 8), (47, 16)].length ∈ (done (placedCells q.cc)).born := by
      show (5 : Nat) ∈ ((List.range 3).map (3 + ·)).filter (fun j ↦ !([3] : List Nat).contains j)
      decide
    have hfr : Fresh2 q.r.m st1.data q.r.O (done (placedCells q.cc)) g 5 :=
      freshT K.loc (B := done (placedCells q.cc)) (more := [(28, 8), (47, 16)]) rfl hro hborn hg
        S2 (List.mem_cons_of_mem _ List.mem_cons_self) fun x hx ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact .inl ⟨rfl, h28⟩
          · exact .inr hap
    exact .done _ (done_goal K (nextM0 hA hm hpc hck hfr (alias_nil rfl)
      (Q' := QD q) ⟨h28, h47, hle, hcells, h54, S2⟩))
  · obtain ⟨hm, ⟨hc, -⟩, hpc⟩ := hl
    rw [eval_notB, null_eval] at hc
    have h54 : g 54 = 0 := by simp at hc; exact hc
    exact stop_goal K hrs hA hm hrsp hpc fun m hmap hnw hs ↦
      stop_alloc K.under.ok K.under.code allocErr10709_walk hmap hnw hs (ProverAsm.Runtime.cause_of_null hcase h54)

/-! ## At 7535 -/

/-- **From 7535**: the prior words' size (`capacity_overflow`, 9713, dead: `cap_cond`), then
`malloc(16 n)`. -/
theorem c2_run (K : KOk ρ k q) {n : Nat} (hn : n = placedCells q.cc) {c : SBool} {S0 S1 : SState}
    (hw : run code jt [9713] (c2 n).i (c2 n).S = some
      [⟨[(c, true)], S0, .at 9713⟩, ⟨[(c, false)], S1, .call "malloc" 7550⟩])
    (hc : ∀ env : Env, c.eval env = false) (hck : chkC n S1 = true)
    (hR : ∀ g st, q.r.At k (mret2 n) (QR q) g st → Eventually ρ.tr (Goal ρ k q) st)
    {g : Nat → BitVec 64} {st : MachineState} (hA : q.r.At k (c2 n) (QC q) g st) :
    Eventually ρ.tr (Goal ρ k q) st := by
  subst hn
  obtain ⟨hg, -, h28, h47, hle, hcells, S0'⟩ := hA.p
  have hrs : (c2 (placedCells q.cc)).rs = rs0 ++ [(28, 8), (47, 16)] := rfl
  have hn3 := (placedCells_le q.cc).2
  refine K.under.walk hA (K.cut47 rfl ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩ hg h28 List.mem_cons_self S0') hw ⟨trivial, rfl, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨-, ⟨hc1, -⟩, -⟩ := hl
    rw [hc] at hc1
    simp at hc1
  obtain ⟨hm, -, hpc⟩ := hl
  have hrdi : (reg st1.data .rdi).toNat = 16 * placedCells q.cc := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi _ (pre_reg (v := .lit (16 * placedCells q.cc)) hck (by simp))]
    exact toNat_ofNat_lt (Nat.lt_of_le_of_lt (show 16 * placedCells q.cc ≤ 48 by omega)
      (by decide))
  refine (malloc_call (q := q) K.placed K.readsOff K.under.hin.room K.op K.callees.budget K.loc (A := c2 (placedCells q.cc))
    (B := mret2 (placedCells q.cc)) (more := [(47, 16)]) rfl rfl hA h28
    (fun p hp ↦ by rw [List.mem_singleton.1 hp]; exact List.mem_singleton_self _)
    (h4_47 hrs hg (List.mem_singleton_self _)) S0' hm hpc rfl hck (fun x hx ↦ hx)
    (pre_reg hck (by simp)) rfl (by have := (placedCells_le q.cc).1; omega) hrdi
    (Q' := QR q) fun st2 h ↦ ?_).bindR fun st2 h ↦ ?_
  · have keep : ∀ j, j ≠ 54 → gC [] [(.rax, 54)] [] ((c2 (placedCells q.cc)).envAt k g st.data)
        st2.data j = g j := fun j hj ↦ gC_keepM rfl (by simp [exOf]; omega)
    have g54 : gC [] [(.rax, 54)] [] ((c2 (placedCells q.cc)).envAt k g st.data) st2.data 54 =
        reg st2.data .rax := rfl
    refine ⟨by rw [keep 28 (by decide)]; exact h28, by rw [keep 47 (by decide)]; exact h47, hle,
      fun i hi ↦ by rw [keep (50 + i) (by omega)]; exact hcells i hi, ?_⟩
    rw [g54, keep 47 (by decide)]
    rcases h with ⟨h0, S2⟩ | ⟨h0, S2⟩
    · exact .inl ⟨h0, S2⟩
    · exact .inr ⟨h0, S2⟩
  · rcases h with h | h
    · exact hR _ _ h
    · exact .done _ (.inr (.inr h))

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells
