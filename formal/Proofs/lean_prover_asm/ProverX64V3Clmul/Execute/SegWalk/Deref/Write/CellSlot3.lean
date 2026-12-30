module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.CellSlot

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: `Cell`'s slot of `a3`

`Cell`'s prologue re-bases again at directive 7005 (`a3t`), after `a2`'s slot: a piece
(`cellX`) over the cell `a3`, its own ghosts `a3`, `a2`'s 8 bytes and `a2`'s cell `x` (its word's
lanes `64` to `66`, its state `67`, `ex3`). The slot of `a3` (`w3`) as `a2`'s, the cell (`c3`),
its word read to `192(%rsp)`, then the tails' entries by the two cells' states (`wC3`, `Tail3`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF AtP LPre Shape Stepped ExOk PPb PCb
  gE retOk_of)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell CellState)

@[expose] public section

/-- The frame range the slot of `a3` writes: its word at `192(%rsp)`. -/
def fr3 : List (Nat × Nat) := [(192, 24)]

/-- The slot of `a3`'s own ghosts: `a3`, `a2`'s 8 bytes, `a2`'s cell `x`'s word's lanes and
state. -/
def ex3 (a3 v32 : Nat) (x : Cell) : List (Nat × BitVec 64) :=
  [(56, BitVec.ofNat 64 a3), (63, BitVec.ofNat 64 v32), (64, x.word.c0.lane.toBitVec),
    (65, x.word.c1.lane.toBitVec), (66, x.word.c2.lane.toBitVec),
    (67, BitVec.ofNat 64 (stateCode x.state))]

/-- **The slot of `a3`'s entry**, at the piece's machine: RDI the segment, EBP `x`'s state, R12
`a2`, R9 `a3`, ECX and EDX the first own range; the segment at `0(%rsp)`, `a2`'s 8 bytes at `32`,
`a3` at `24` and `48`, `x`'s word at `528`. -/
structure SlotIn3 (d : HCtx) (a2 a3 v32 : Nat) (x : Cell) : Prop where
  rdi : reg d.m0 .rdi = d.sa
  rbp : reg d.m0 .rbp = BitVec.ofNat 64 (stateCode x.state)
  r12 : reg d.m0 .r12 = BitVec.ofNat 64 a2
  r9 : reg d.m0 .r9 = BitVec.ofNat 64 a3
  own : OwnRegs d.s.seg.own d.m0
  segW : WordAt d.m0.dmem d.R 8 d.sa.toNat
  a2W8 : WordAt d.m0.dmem (d.R + 32#64) 8 v32
  a3W : WordAt d.m0.dmem (d.R + 24#64) 8 a3
  a3W48 : WordAt d.m0.dmem (d.R + 48#64) 8 a3
  c2W : WordE d.m0.dmem (d.R + 528#64) x.word

/-- **At a tail's entry** `i`: the slot of `a3` done, its word read; the tail by the cells'
states (`x` `a2`'s cell). -/
def Tail3 [Host] (k : Nat) (X : PCtx) (x : Cell) (st : MachineState) : Prop :=
  ∃ i ∈ [7133, 7153, 7194], st.pc = Host.addrOf (k + i) ∧
    (∃ g, At2 k X.d.m0 8 (Out X.d) NoH (tailCut i)
      (fun g m ↦ PF X fr3 (X.d.s.slot X.t).2 (fun _ ↦ True) g m ∧ GetKit.OW X g) g st) ∧
    ((i = 7133 ∧ x.state = .written) ∨
      (i = 7153 ∧ x.state ≠ .written ∧ (X.d.s.slot X.t).1.state = .written) ∨
      (i = 7194 ∧ x.state ≠ .written ∧ (X.d.s.slot X.t).1.state ≠ .written))

end

public section

variable [Host] {E : RunCfg} {k : Nat} {X : PCtx} {a2 a3 v32 : Nat} {x : Cell}

omit [Host] in
theorem exOk_ex3 (hex : X.ex = ex3 a3 v32 x) : ExOk X := fun p hp ↦ by
  rw [hex] at hp ⊢
  simp only [ex3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl⟩

omit [Host] in
/-- A state's test against `2`, written. -/
theorem state_eq2 (cs : CellState) :
    CmpOp.apply .eq .W8 (BitVec.ofNat 64 (stateCode cs)) (BitVec.ofNat 64 2) =
      decide (cs = .written) := by
  cases cs <;> rfl

omit [Host] in
/-- A word's three lanes from frame words at `o`, `o + 8`, `o + 16`. -/
theorem wordE_of {d : DataMem} {R : BitVec 64} {o : Nat} {v : LeanVM.Parameters.E}
    (h0 : WordAt d (R + BitVec.ofNat 64 o) 8 v.c0.lane.toNat)
    (h1 : WordAt d (R + BitVec.ofNat 64 (o + 8)) 8 v.c1.lane.toNat)
    (h2 : WordAt d (R + BitVec.ofNat 64 (o + 16)) 8 v.c2.lane.toNat) :
    WordE d (R + BitVec.ofNat 64 o) v := by
  refine ⟨h0, ?_, ?_⟩
  · rwa [BitVec.add_assoc, show BitVec.ofNat 64 o + 8#64 = BitVec.ofNat 64 (o + 8) by
      rw [BitVec.ofNat_add]]
  · rwa [BitVec.add_assoc, show BitVec.ofNat 64 o + 16#64 = BitVec.ofNat 64 (o + 16) by
      rw [BitVec.ofNat_add]]

omit [Host] in
/-- A word's three lanes as frame words. -/
theorem wordE_parts {d : DataMem} {R : BitVec 64} {o : Nat} {v : LeanVM.Parameters.E}
    (h : WordE d (R + BitVec.ofNat 64 o) v) :
    WordAt d (R + BitVec.ofNat 64 o) 8 v.c0.lane.toNat ∧
      WordAt d (R + BitVec.ofNat 64 (o + 8)) 8 v.c1.lane.toNat ∧
      WordAt d (R + BitVec.ofNat 64 (o + 16)) 8 v.c2.lane.toNat := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, ?_, ?_⟩
  · rwa [BitVec.add_assoc, show BitVec.ofNat 64 o + 8#64 = BitVec.ofNat 64 (o + 8) by
      rw [BitVec.ofNat_add]] at h1
  · rwa [BitVec.add_assoc, show BitVec.ofNat 64 o + 16#64 = BitVec.ofNat 64 (o + 16) by
      rw [BitVec.ofNat_add]] at h2

/-- **The slot of `a3`'s entry is at `a3t`.** -/
theorem a3t_at (HX : HFrame X.d) (hex : X.ex = ex3 a3 v32 x) (ha3 : a3 < 2 ^ 28)
    (hv : v32 % 2 ^ 32 = a2) (hdf : X.d.m0.df = false) (I : SlotIn3 X.d a2 a3 v32 x) :
    At2 k X.d.m0 8 (Out X.d) NoH a3t (PF X fr3 X.d.s fun _ ↦ True) (gE X)
      ⟨X.d.m0, Host.addrOf (k + a3t.i)⟩ := by
  have hg : Gh X (gE X) := PutKit.gE_gh HX (exOk_ex3 hex)
  have g56 : gE X 56 = BitVec.ofNat 64 a3 :=
    hg.ex (56, BitVec.ofNat 64 a3) (by rw [hex]; simp [ex3])
  have g63 : gE X 63 = BitVec.ofNat 64 v32 :=
    hg.ex (63, BitVec.ofNat 64 v32) (by rw [hex]; simp [ex3])
  have g64 : gE X 64 = x.word.c0.lane.toBitVec :=
    hg.ex (64, x.word.c0.lane.toBitVec) (by rw [hex]; simp [ex3])
  have g65 : gE X 65 = x.word.c1.lane.toBitVec :=
    hg.ex (65, x.word.c1.lane.toBitVec) (by rw [hex]; simp [ex3])
  have g66 : gE X 66 = x.word.c2.lane.toBitVec :=
    hg.ex (66, x.word.c2.lane.toBitVec) (by rw [hex]; simp [ex3])
  have g67 : gE X 67 = BitVec.ofNat 64 (stateCode x.state) :=
    hg.ex (67, BitVec.ofNat 64 (stateCode x.state)) (by rw [hex]; simp [ex3])
  obtain ⟨b0, b1⟩ := PutKit.base_rs (k := k) (B := a3t) (rest := []) rfl (g := gE X)
    (d := X.d.m0)
  rw [hg.base] at b0
  rw [hg.sa] at b1
  obtain ⟨o0, o1, o2, o3⟩ := PutKit.own_lt HX
  have hv64 : v32 < 2 ^ 64 := by have := FrameAddress.wordAt_lt I.a2W8; simpa using this
  have hn : X.d.n < 2 ^ 64 := by
    have := FrameAddress.wordAt_lt HX.on.held.full.pages.2; simpa using this
  have hS := HX.on.held.full
  obtain ⟨w0, w1, w2⟩ := wordE_parts (o := 528) I.c2W
  refine PutKit.at_start HX (exOk_ex3 hex) rfl rfl rfl rfl rfl hdf (os := cellOs) rfl (by decide)
    (fun p hp ↦ ?_) (fun w hw ↦ ?_)
  · simp only [a3t, mkC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf X.d.m0 = (a3t.envAt k _ X.d.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, HX.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show X.d.m0.regs.get64 .rdi = (a3t.envAt k _ X.d.m0).base 1 + BitVec.ofInt 64 0
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact I.rdi
    · show X.d.m0.regs.get64 .rcx =
        (Sym.un (.bytes 0 4) .W64 (.var 40)).eval (a3t.envAt k (gE X) X.d.m0)
      rw [Arith.Put.u32v_eval (show (a3t.envAt k (gE X) X.d.m0).vars 40 = _ from hg.own0) o0]
      exact I.own.1
    · show X.d.m0.regs.get64 .rdx =
        (Sym.un (.bytes 0 4) .W64 (.var 41)).eval (a3t.envAt k (gE X) X.d.m0)
      rw [Arith.Put.u32v_eval (show (a3t.envAt k (gE X) X.d.m0).vars 41 = _ from hg.own1) o1]
      exact I.own.2
    · show X.d.m0.regs.get64 .rbp = gE X 67
      rw [g67]; exact I.rbp
    · show X.d.m0.regs.get64 .r12 = (Sym.un .trunc .W32 (.var 63)).eval (a3t.envAt k (gE X) X.d.m0)
      rw [trunc_val (show (Sym.var 63).eval (a3t.envAt k (gE X) X.d.m0) = _ from g63), hv]
      exact I.r12
    · show X.d.m0.regs.get64 .r9 = gE X 56
      rw [g56]; exact I.r9
    · exact ((PutKit.gE_fixed (X := X)).regs .r15).symm
  · simp only [a3t, mkC, cellWS, cellW, c2W, segWC, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show WordAt _ ((a3t.envAt k (gE X) X.d.m0).base 0 + BitVec.ofNat 64 32) 8 (gE X 56).toNat
      rw [b0, g56, toNat_ofNat_lt (by omega)]
      exact FrameAddress.frameW (o := 24) I.a3W
    · show WordAt _ ((a3t.envAt k (gE X) X.d.m0).base 0 + BitVec.ofNat 64 8) 8
        ((a3t.envAt k (gE X) X.d.m0).base 1 + BitVec.ofInt 64 0).toNat
      rw [b0, b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact FrameAddress.frameW (o := 0)
        (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact I.segW)
    · show WordAt _ ((a3t.envAt k (gE X) X.d.m0).base 0 + BitVec.ofNat 64 40) 8 (gE X 63).toNat
      rw [b0, g63, toNat_ofNat_lt hv64]
      exact FrameAddress.frameW (o := 32) I.a2W8
    · show WordAt _ ((a3t.envAt k (gE X) X.d.m0).base 0 + BitVec.ofNat 64 56) 8 (gE X 56).toNat
      rw [b0, g56, toNat_ofNat_lt (by omega)]
      exact FrameAddress.frameW (o := 48) I.a3W48
    · show WordAt _ ((a3t.envAt k (gE X) X.d.m0).base 0 + BitVec.ofNat 64 536) 8 (gE X 64).toNat
      rw [b0, g64]
      exact FrameAddress.frameW (o := 528) w0
    · show WordAt _ ((a3t.envAt k (gE X) X.d.m0).base 0 + BitVec.ofNat 64 544) 8 (gE X 65).toNat
      rw [b0, g65]
      exact FrameAddress.frameW (o := 536) w1
    · show WordAt _ ((a3t.envAt k (gE X) X.d.m0).base 0 + BitVec.ofNat 64 552) 8 (gE X 66).toNat
      rw [b0, g66]
      exact FrameAddress.frameW (o := 544) w2
    · show WordAt _ ((a3t.envAt k (gE X) X.d.m0).base 1 + BitVec.ofNat 64 224) 4 (gE X 40).toNat
      rw [b1, hg.own0, toNat_ofNat_lt (by omega)]
      exact hS.seg.own.1
    · show WordAt _ ((a3t.envAt k (gE X) X.d.m0).base 1 + BitVec.ofNat 64 228) 4 (gE X 41).toNat
      rw [b1, hg.own1, toNat_ofNat_lt (by omega)]
      exact hS.seg.own.2.1
    · show WordAt _ ((a3t.envAt k (gE X) X.d.m0).base 1 + BitVec.ofNat 64 232) 4 (gE X 42).toNat
      rw [b1, hg.own2, toNat_ofNat_lt (by omega)]
      exact hS.seg.own.2.2.1
    · show WordAt _ ((a3t.envAt k (gE X) X.d.m0).base 1 + BitVec.ofNat 64 236) 4 (gE X 43).toNat
      rw [b1, hg.own3, toNat_ofNat_lt (by omega)]
      exact hS.seg.own.2.2.2
    · show WordAt _ ((a3t.envAt k (gE X) X.d.m0).base 1 + BitVec.ofNat 64 72) 8 (gE X 45).toNat
      rw [b1, hg.pgt]
      exact hS.pages.1
    · show WordAt _ ((a3t.envAt k (gE X) X.d.m0).base 1 + BitVec.ofNat 64 80) 8 (gE X 46).toNat
      rw [b1, hg.n, toNat_ofNat_lt hn]
      exact hS.pages.2

/-! ## From `c3` to the tails -/

/-- **From `c3` to a tail's entry**: the cell's word read, the tail by the two states. -/
theorem c3_tail (hR : E.Ok) (hI : HIn E X.d) (hp : Placed code k) (HL : LPre X fr3 cellOs) (hex : X.ex = ex3 a3 v32 x)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH c3 (PCb X fr3 X.d.s) g st) :
    Eventually E.tr (Tail3 k X x) st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, shc3, shT⟩ := shapes
  obtain ⟨hg, -, σ2, h2, tb2, hs, hcell, -, -⟩ := hA.p
  have g67 : g 67 = BitVec.ofNat 64 (stateCode x.state) :=
    hg.ex (67, BitVec.ofNat 64 (stateCode x.state)) (by rw [hex]; simp [ex3])
  have hb2 : (c3.envAt k g st.data).base 2 = g 22 :=
    PutKit.base2 (k := k) (B := c3) (j := 22) (n := 32) rfl
  have eS : CmpOp.apply .eq .W8 ((Sym.load 2 28 1).eval (c3.envAt k g st.data))
      (BitVec.ofNat 64 2) = decide ((X.d.s.slot X.t).1.state = .written) := by
    rw [Arith.Put.load_word hb2 hcell.state, state_eq2]
  have eX : CmpOp.apply .eq .W8 (g 67) (BitVec.ofNat 64 2) = decide (x.state = .written) := by
    rw [g67, state_eq2]
  have leaf : ∀ i ∈ [7133, 7153, 7194], ∀ S ∈ [wC3.S0, wC3.S1], ∀ {st' : MachineState},
      Match (c3.envAt k g st.data) S st'.data → st'.pc = Host.addrOf (k + (tailCut i).i) →
      ∃ g', At2 k X.d.m0 8 (Out X.d) NoH (tailCut i)
        (fun g m ↦ PF X fr3 (X.d.s.slot X.t).2 (fun _ ↦ True) g m ∧ GetKit.OW X g) g' st' := by
    intro i hi S hS st' hm hpc
    exact ⟨_, GetKit.cell_leaf (limF := [(0, 200, 224)]) (limS := []) (σ := σRd3) HL shc3 rfl
      (D := cellDirty) (fun x hx ↦ by
        simp only [c3, mkC, List.mem_append, List.mem_singleton] at hx
        exact hx.imp id fun h ↦ by subst h; exact ⟨rfl, le_rfl⟩)
      (shT i hi) rfl hA (PutKit.lookup_none (ks := [24, 25, 26]) rfl (by decide)) ⟨rfl, rfl, rfl⟩
      (ok_C3 i hi S hS).1 (ok_C3 i hi S hS).2 (by decide) (.inl ⟨rfl, rfl⟩) trivial hm hpc⟩
  refine At2.walkE hR hp hA (PutKit.cut_cell hR hI shc3 hA.p) wC3 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
      trivial⟩
  · have h1 : (!CmpOp.apply .eq .W8 ((Sym.load 2 28 1).eval (c3.envAt k g st.data))
        (BitVec.ofNat 64 2)) = true := hcd.1
    have h2 : (!CmpOp.apply .eq .W8 (g 67) (BitVec.ofNat 64 2)) = true := hcd.2.1
    rw [eS] at h1
    rw [eX] at h2
    exact .done _ ⟨7194, by simp, hpc, leaf 7194 (by simp) _ (by simp) hm hpc,
      .inr (.inr ⟨rfl, by simpa using h2, by simpa using h1⟩)⟩
  · have h1 : (!CmpOp.apply .eq .W8 ((Sym.load 2 28 1).eval (c3.envAt k g st.data))
        (BitVec.ofNat 64 2)) = false := hcd.1
    have h2 : (!CmpOp.apply .eq .W8 (g 67) (BitVec.ofNat 64 2)) = true := hcd.2.1
    rw [eS] at h1
    rw [eX] at h2
    exact .done _ ⟨7153, by simp, hpc, leaf 7153 (by simp) _ (by simp) hm hpc,
      .inr (.inl ⟨rfl, by simpa using h2, by simpa using h1⟩)⟩
  · have h2 : (!CmpOp.apply .eq .W8 (g 67) (BitVec.ofNat 64 2)) = false := hcd.1
    rw [eX] at h2
    exact .done _ ⟨7133, by simp, hpc, leaf 7133 (by simp) _ (by simp) hm hpc,
      .inl ⟨rfl, by simpa using h2⟩⟩

/-! ## The slot of `a3` -/

/-- `w3`'s tests' values at `a3t`. -/
theorem w3_tests (HL : LPre X fr3 cellOs) {g : Nat → BitVec 64} (hg : Gh X g)
    (h56 : g 56 = BitVec.ofNat 64 X.t) {d : MachineData} :
    (pageF (.un .trunc .W32 (.var 56))).eval (a3t.envAt k g d) =
      decide (¬ X.t / 65536 < X.d.n) ∧
    (belowF (.un (.bytes 0 4) .W64 (.var 40)) (.var 56)).eval (a3t.envAt k g d) =
      decide (X.t < X.d.s.seg.own.1.1) ∧
    (ltF (.var 56) (.un (.bytes 0 4) .W64 (.var 41))).eval (a3t.envAt k g d) =
      decide (X.t < X.d.s.seg.own.1.2) ∧
    (belowF (.un (.bytes 0 4) .W64 (.var 42)) (.var 56)).eval (a3t.envAt k g d) =
      decide (X.t < X.d.s.seg.own.2.1) ∧
    (ltF (.var 56) (.un (.bytes 0 4) .W64 (.var 43))).eval (a3t.envAt k g d) =
      decide (X.t < X.d.s.seg.own.2.2) := by
  obtain ⟨o0, o1, o2, o3⟩ := PutKit.own_lt HL.toHFrame
  have ht : X.t < 2 ^ 28 := HL.tlt
  have hn : X.d.n < 2 ^ 64 := by
    have := FrameAddress.wordAt_lt HL.on.held.full.pages.2; simpa using this
  have ly : Lo32 (a3t.envAt k g d) (.var 56) X.t :=
    lo32_var (j := 56) h56 (Nat.mod_eq_of_lt (by omega))
  exact ⟨pageF_eval (lo32_trunc ly) (show (a3t.envAt k g d).vars 46 = _ from hg.n) (by omega) hn,
    belowF_eval (lo32_u32v (show (a3t.envAt k g d).vars 40 = _ from hg.own0) o0) ly o0
      (by omega),
    ltF_eval ly (lo32_u32v (show (a3t.envAt k g d).vars 41 = _ from hg.own1) o1) (by omega) o1,
    belowF_eval (lo32_u32v (show (a3t.envAt k g d).vars 42 = _ from hg.own2) o2) ly o2
      (by omega),
    ltF_eval ly (lo32_u32v (show (a3t.envAt k g d).vars 43 = _ from hg.own3) o3) (by omega) o3⟩

/-- **The slot of `a3`**, from `a3t` to a tail's entry, or a stop entry. -/
theorem slot3 (hR : E.Ok) (hF : E.Full) (hI : HIn E X.d) (hp : Placed code k) (hO : OverE E X.d.rt X.d.S) (HL : LPre X fr3 cellOs)
    (hex : X.ex = ex3 a3 v32 x) (ht : X.t = a3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH a3t (PF X fr3 X.d.s fun _ ↦ True) g st) :
    Eventually E.tr (fun st' ↦ Tail3 k X x st' ∨ E.Stp st') st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, sha3, shpg3, shov3, shc3, -⟩ := shapes
  obtain ⟨hg, -, -⟩ := hA.p
  have h56 : g 56 = BitVec.ofNat 64 X.t := by
    rw [ht]; exact hg.ex (56, BitVec.ofNat 64 a3) (by rw [hex]; simp [ex3])
  obtain ⟨tP, tbA, tlA, tbB, tlB⟩ := w3_tests (k := k) HL hg h56 (d := st.data)
  have hT : X.t < 2 ^ 28 := HL.tlt
  have ly : Lo32 (a3t.envAt k g st.data) (.var 56) X.t :=
    lo32_var (j := 56) h56 (Nat.mod_eq_of_lt (by omega))
  obtain ⟨-, -, vC, vA⟩ := ok_vals
  have hpo : ∀ t, X.d.s.own t = true → t < pageCells * X.d.n := HL.toHFrame.ownPaged
  have pg : X.d.s.own X.t = true → X.t / 65536 < X.d.n → ∀ {st' : MachineState},
      Match (a3t.envAt k g st.data) w3.S3 st'.data → st'.pc = Host.addrOf (k + pg3.i) →
      Eventually E.tr (fun st' ↦ Tail3 k X x st' ∨ E.Stp st') st' := by
    intro hown hidx st' hm hpc
    obtain ⟨g1, hB⟩ := PutKit.pg_leaf HL sha3 shpg3 rfl rfl hA rfl (a34 := .lit 0)
      (a36 := rgC w3.S3 .rax) (a37 := rgC w3.S3 .rcx) ok_3P.1 ok_3P.2
      (by rw [vA]; exact PutKit.offE_eval (show (Sym.var 56).eval (a3t.envAt k g st.data) = _
        from h56) (by omega))
      (by rw [vC]; exact shr16_val (lo32_trunc ly) (by omega)) rfl hown hidx hm hpc
    refine At2.walkE hR hp hB (PutKit.cut_pg hR hI shpg3 (by decide) hB.p) wG3 ⟨trivial, trivial⟩ ⟨fun st'' ⟨hm', _, hpc'⟩ ↦ ?_, trivial⟩
    obtain ⟨g2, hC⟩ := PutKit.pgCell_leaf HL shpg3 shc3 rfl rfl hB rfl (σx := []) ok_G3.1
      ok_G3.2.1 rfl hm' hpc'
    exact (c3_tail hR hI hp HL hex hC).monoR fun _ h ↦ .inl h
  have ov : X.d.s.own X.t = false → ∀ {S : SState}, S ∈ [w3.S0, w3.S1] →
      ∀ {st' : MachineState}, Match (a3t.envAt k g st.data) S st'.data →
      Stop.Ok (a3t.envAt k g st.data) k st' (.call overLabel ov3.i) →
      Eventually E.tr (fun st' ↦ Tail3 k X x st' ∨ E.Stp st') st' := by
    intro hown S hS st' hm hpc
    obtain ⟨c1, c2', c3', c4, c5, c6⟩ := ok_3O S hS
    refine (PutKit.over_leafL hF hI hO HL sha3 rfl shov3 rfl rfl hA rfl (.refl _) hown (a34 := .lit 1) c1 c2'
      c3' c4 c5 c6 (lo32_toNat ly (by omega)) rfl hm hpc).bindR fun st1 h ↦ ?_
    rcases h with ⟨g1, hB⟩ | h
    · refine At2.walkE hR hp hB (PutKit.cut_cell hR hI shov3 hB.p) wO3 ⟨trivial, trivial⟩ ⟨fun st'' ⟨hm', _, hpc'⟩ ↦ ?_, trivial⟩
      obtain ⟨g2, hC⟩ := PutKit.cell_move HL shov3 shc3 rfl hB rfl ok_O3.1 ok_O3.2 hm' hpc'
      exact (c3_tail hR hI hp HL hex hC).monoR fun _ h ↦ .inl h
    · exact .done _ (.inr h)
  refine At2.walkE hR hp hA (PutKit.cut0 hR hI sha3 hg _) w3 ⟨retOk_of (A := a3t) rfl, retOk_of (A := a3t) rfl, trivial, trivial,
      trivial, trivial, retOk_of (A := a3t) rfl, retOk_of (A := a3t) rfl, trivial, trivial,
      trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨_, hcd, _⟩ ↦ ?_,
      fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨_, hcd, _⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨_, hcd, _⟩ ↦ ?_,
      fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  -- below both ranges' starts
  · have h1 : (belowF (.un (.bytes 0 4) .W64 (.var 42)) (.var 56)).eval
        (a3t.envAt k g st.data) = true := hcd.1
    have h2 : (belowF (.un (.bytes 0 4) .W64 (.var 40)) (.var 56)).eval
        (a3t.envAt k g st.data) = true := hcd.2.1
    rw [tbB] at h1
    rw [tbA] at h2
    exact ov (not_own (by unfold OwnP; simp at h1 h2; omega)) (by simp) hm hpc
  · have h1 : (!(ltF (.var 56) (.un (.bytes 0 4) .W64 (.var 43))).eval
        (a3t.envAt k g st.data)) = true := hcd.1
    have h2 : (belowF (.un (.bytes 0 4) .W64 (.var 42)) (.var 56)).eval
        (a3t.envAt k g st.data) = false := hcd.2.1
    have h3 : (belowF (.un (.bytes 0 4) .W64 (.var 40)) (.var 56)).eval
        (a3t.envAt k g st.data) = true := hcd.2.2.1
    rw [tlB] at h1
    rw [tbB] at h2
    rw [tbA] at h3
    exact ov (not_own (by unfold OwnP; simp at h1 h2 h3; omega)) (by simp) hm hpc
  · -- the page past the table: dead, an own cell's page is one of the `n`
    have h1 : (pageF (.un .trunc .W32 (.var 56))).eval (a3t.envAt k g st.data) = true := hcd.1
    have h2 : (!(ltF (.var 56) (.un (.bytes 0 4) .W64 (.var 43))).eval
        (a3t.envAt k g st.data)) = false := hcd.2.1
    have h3 : (belowF (.un (.bytes 0 4) .W64 (.var 42)) (.var 56)).eval
        (a3t.envAt k g st.data) = false := hcd.2.2.1
    rw [tP] at h1
    rw [tlB] at h2
    rw [tbB] at h3
    exact absurd (ownPaged_page_lt hpo (t := X.t)
        (own_of (by unfold OwnP; simp at h2 h3; omega)))
      (by simpa [pageCells] using h1)
  · have h1 : (pageF (.un .trunc .W32 (.var 56))).eval (a3t.envAt k g st.data) = false := hcd.1
    have h2 : (!(ltF (.var 56) (.un (.bytes 0 4) .W64 (.var 43))).eval
        (a3t.envAt k g st.data)) = false := hcd.2.1
    have h3 : (belowF (.un (.bytes 0 4) .W64 (.var 42)) (.var 56)).eval
        (a3t.envAt k g st.data) = false := hcd.2.2.1
    rw [tP] at h1
    rw [tlB] at h2
    rw [tbB] at h3
    exact pg (own_of (by unfold OwnP; simp at h2 h3; omega)) (by simpa using h1) hm hpc
  · -- the page past the table: dead, an own cell's page is one of the `n`
    have h1 : (pageF (.un .trunc .W32 (.var 56))).eval (a3t.envAt k g st.data) = true := hcd.1
    have h2 : (ltF (.var 56) (.un (.bytes 0 4) .W64 (.var 41))).eval
        (a3t.envAt k g st.data) = true := hcd.2.1
    have h3 : (belowF (.un (.bytes 0 4) .W64 (.var 40)) (.var 56)).eval
        (a3t.envAt k g st.data) = false := hcd.2.2.1
    rw [tP] at h1
    rw [tlA] at h2
    rw [tbA] at h3
    exact absurd (ownPaged_page_lt hpo (t := X.t)
        (own_of (by unfold OwnP; simp at h2 h3; omega)))
      (by simpa [pageCells] using h1)
  · have h1 : (pageF (.un .trunc .W32 (.var 56))).eval (a3t.envAt k g st.data) = false := hcd.1
    have h2 : (ltF (.var 56) (.un (.bytes 0 4) .W64 (.var 41))).eval
        (a3t.envAt k g st.data) = true := hcd.2.1
    have h3 : (belowF (.un (.bytes 0 4) .W64 (.var 40)) (.var 56)).eval
        (a3t.envAt k g st.data) = false := hcd.2.2.1
    rw [tP] at h1
    rw [tlA] at h2
    rw [tbA] at h3
    exact pg (own_of (by unfold OwnP; simp at h2 h3; omega)) (by simpa using h1) hm hpc
  · have h1 : (belowF (.un (.bytes 0 4) .W64 (.var 42)) (.var 56)).eval
        (a3t.envAt k g st.data) = true := hcd.1
    have h2 : (ltF (.var 56) (.un (.bytes 0 4) .W64 (.var 41))).eval
        (a3t.envAt k g st.data) = false := hcd.2.1
    rw [tbB] at h1
    rw [tlA] at h2
    exact ov (not_own (by unfold OwnP; simp at h1 h2; omega)) (by simp) hm hpc
  · have h1 : (!(ltF (.var 56) (.un (.bytes 0 4) .W64 (.var 43))).eval
        (a3t.envAt k g st.data)) = true := hcd.1
    have h2 : (belowF (.un (.bytes 0 4) .W64 (.var 42)) (.var 56)).eval
        (a3t.envAt k g st.data) = false := hcd.2.1
    have h3 : (ltF (.var 56) (.un (.bytes 0 4) .W64 (.var 41))).eval
        (a3t.envAt k g st.data) = false := hcd.2.2.1
    rw [tlB] at h1
    rw [tbB] at h2
    rw [tlA] at h3
    exact ov (not_own (by unfold OwnP; simp at h1 h2 h3; omega)) (by simp) hm hpc
  · -- the page past the table: dead, an own cell's page is one of the `n`
    have h1 : (pageF (.un .trunc .W32 (.var 56))).eval (a3t.envAt k g st.data) = true := hcd.1
    have h2 : (!(ltF (.var 56) (.un (.bytes 0 4) .W64 (.var 43))).eval
        (a3t.envAt k g st.data)) = false := hcd.2.1
    have h3 : (belowF (.un (.bytes 0 4) .W64 (.var 42)) (.var 56)).eval
        (a3t.envAt k g st.data) = false := hcd.2.2.1
    rw [tP] at h1
    rw [tlB] at h2
    rw [tbB] at h3
    exact absurd (ownPaged_page_lt hpo (t := X.t)
        (own_of (by unfold OwnP; simp at h2 h3; omega)))
      (by simpa [pageCells] using h1)
  · have h1 : (pageF (.un .trunc .W32 (.var 56))).eval (a3t.envAt k g st.data) = false := hcd.1
    have h2 : (!(ltF (.var 56) (.un (.bytes 0 4) .W64 (.var 43))).eval
        (a3t.envAt k g st.data)) = false := hcd.2.1
    have h3 : (belowF (.un (.bytes 0 4) .W64 (.var 42)) (.var 56)).eval
        (a3t.envAt k g st.data) = false := hcd.2.2.1
    rw [tP] at h1
    rw [tlB] at h2
    rw [tbB] at h3
    exact pg (own_of (by unfold OwnP; simp at h2 h3; omega)) (by simpa using h1) hm hpc

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
