module

public import ProverX64V3Clmul.Execute.SegWalk.Set.Mid
public import ProverX64V3Clmul.Execute.SegWalk.Set.Cells.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Arith
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Setup
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Call

/-!
# `walk::<Segment>`'s `Set` handler (x86-64), `cells`: the cuts' frame and steps

The piece's cuts (`Set.Cells.Cuts`) run as `At2` over the handler's entry `c.m0`, with `fsz = 8`
(ghost 17, region 0's base, is `R - 8`) and `FrameAddress.Out` for what `ExecError::new` writes
outside the frame. As `Arith/Cells/`, for one cell stored at `64(%rsp)`:

- `gE`: the entry's ghosts (`fp`, the program, the pc), `Gh` what every cut keeps;
- `PF`: the ghosts, the direction flag, memory changed only at `64(%rsp)` (`cellW`) since the
  entry;
- `entry_at`: the entry is at the cut `entry`;
- `next_rs`: a leaf at a cut over `rs`, `PF` carried;
- `op_end`: at a cut over `rs` with `dirtyRs`, the handler's end so far (`OpEnd`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame edgeOk2_lim sub8_add frame_sub)

@[expose] public section

/-- What `cells` writes on its way to `put`: `c` at `64(%rsp)`. -/
abbrev cellW (c : OpCtx) : BitVec 64 → Prop := InRange (c.R + 64#64) 8

/-- **The entry's ghosts**: the fixed ones of `c.m0` with `fsz = 8`; `fp`, the program, the pc. -/
def gE [Kraken.Labels] (c : OpCtx) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG c.m0 8 j
  else if j = 30 then BitVec.ofNat 64 c.fp else if j = 31 then BitVec.ofNat 64 c.prog
  else if j = 32 then BitVec.ofNat 64 c.pc else 0

/-- **The ghosts every cut keeps.** -/
structure Gh (c : OpCtx) (g : Nat → BitVec 64) : Prop where
  base : g 17 = c.R - 8#64
  fp : g 30 = BitVec.ofNat 64 c.fp
  prog : g 31 = BitVec.ofNat 64 c.prog
  pc : g 32 = BitVec.ofNat 64 c.pc

/-- **The facts on the cell's path**: the ghosts, the direction flag, memory changed only in
`cellW` since the entry. -/
def PF (c : OpCtx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh c g ∧ d.df = false ∧ ∀ p, ¬ cellW c p → d.dmem.get? p = c.m0.dmem.get? p

end

public section

variable [Host] {k : Nat} {c : OpCtx}

/-- The regions of a cut over `rs`. -/
theorem regions_rs {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).regions = [(g 17, frameBytes + 8)] := by
  simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hrs, rs]

/-- The base of a cut over `rs`. -/
theorem base_rs {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).base 0 = g 17 := by
  simp [Env.base, regions_rs (k := k) hrs]

theorem gE_gh (H : OpPre c) : Gh c (gE c) where
  base := by
    show fixedG c.m0 8 17 = _
    simp [fixedG, H.rsp]
  fp := rfl
  prog := rfl
  pc := rfl

theorem gE_fixed (H : OpPre c) : Fixed c.m0 8 (gE c) where
  regs r := by
    have : r.idx < 18 := by cases r <;> decide
    simp only [gE, this, ↓reduceIte]
    exact fixedG_reg c.m0 8 r
  ret := by simp [gE, fixedG]
  base := by
    have := (gE_gh H).base
    rw [this, H.rsp, BitVec.sub_add_cancel]

/-- **The environment of a cut over `rs` is well formed**: one region, the frame. -/
theorem wf_rs (H : OpPre c) {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64}
    (hg : Gh c g) {d : MachineData} (hmap : Mapped d.dmem (c.R - 8#64) (frameBytes + 8)) :
    (B.envAt k g d).WFRo := by
  have hreg := regions_rs (k := k) hrs (g := g) (d := d)
  rw [hg.base] at hreg
  refine Env.wf_of_ro (by rw [hreg]; exact ⟨⟨hmap, H.frame.noWrap⟩, trivial⟩) ?_
  intro r r' b b' n n' _ hne h1 h2
  rw [hreg] at h1 h2
  have hr : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
  have hr' : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
  omega

/-- **The entry's state matches the cut `entry`.** -/
theorem entry_match (H : OpPre c) : Match (entry.envAt k (gE c) c.m0) entry.S c.m0 := by
  have hg := gE_gh H
  have hfx := gE_fixed H
  have b0 : (entry.envAt k (gE c) c.m0).base 0 = c.R - 8#64 := by
    rw [base_rs (k := k) rfl]; exact hg.base
  have L := H.locals
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
  · simp only [entry, mkCut, valRegs, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf c.m0 = (entry.envAt k (gE c) c.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · exact (hfx.regs .r8).symm
    · exact (hfx.regs .r13).symm
    · exact (hfx.regs .r12).symm
    · exact (hfx.regs .r14).symm
    · exact (hfx.regs .r10).symm
    · exact (hfx.regs .r15).symm
  · simp only [entry, mkCut, frameWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    change c.m0.dmem.get? ((entry.envAt k (gE c) c.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (entry.envAt k (gE c) c.m0)) i)
    rcases hw with rfl | rfl | rfl <;> dsimp only at hi ⊢ <;> rw [b0]
    · exact known_of_wordAt (FrameAddress.frameW L.fpW)
        (by show (gE c 30).toNat = _; rw [hg.fp]; exact toNat_ofNat_of_wordAt L.fpW le_rfl) i hi
    · exact known_of_wordAt (FrameAddress.frameW L.progW)
        (by show (gE c 31).toNat = _; rw [hg.prog]; exact toNat_ofNat_of_wordAt L.progW le_rfl) i hi
    · exact known_of_wordAt (FrameAddress.frameW L.pcW)
        (by show (gE c 32).toNat = _; rw [hg.pc]
            exact toNat_ofNat_of_wordAt L.pcW (by decide)) i hi

/-- **The entry is at the cut `entry`.** -/
theorem entry_at (H : OpPre c) :
    At2 k c.m0 8 (Out c.toHCtx) NoH entry (PF c) (gE c) ⟨c.m0, Host.addrOf (k + 4650)⟩ where
  pc := rfl
  fixed := gE_fixed H
  wf := wf_rs H rfl (gE_gh H) H.frame.mapped
  m := entry_match H
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := regions_rs (k := k) (B := entry) rfl (g := gE c) (d := c.m0)
    rw [(gE_gh H).base] at hreg
    have hr' : (entry.envAt k (gE c) c.m0).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr1 : r < 1 := (List.getElem?_eq_some_iff.mp hr').1
    obtain rfl : r = 0 := by omega
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    exact out_frame H.toHFrame
  born r hr := by cases hr
  p := ⟨gE_gh H, H.on.df, fun _ _ ↦ rfl⟩

/-! ## The steps -/

/-- A range of region 0 (`R - 8`, `frameBytes + 8` bytes) as numbers. -/
theorem inLim_frame (H : OpPre c) {env : Env}
    (hreg : env.regions = [(c.R - 8#64, frameBytes + 8)]) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameBytes + 8)) = true) {a : BitVec 64}
    (ha : InLim env lim a) : InRange (frameReg c.R).1 (frameReg c.R).2 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rw [hreg, hq'.1] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hnw : NoWrap (c.R - 8#64) frameRegBytes := H.frame.noWrap
  show InRange (c.R - 8#64) frameRegBytes a
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
  simp only [frameRegBytes, frameBytes] at *
  omega

/-- `64(%rsp)` is a frame byte. -/
theorem cellW_frame (H : OpPre c) {p : BitVec 64} (h : cellW c p) :
    InRange (frameReg c.R).1 (frameReg c.R).2 p :=
  (frame_sub H.toHFrame (j := 72) (n := 8) (by decide) (by decide) (by decide)).2.2 p h

/-- A byte of the range `(0, 72, 80)` of a cut over `rs` is `cellW`'s. -/
theorem inLim_cellW (H : OpPre c) {env : Env}
    (hreg : env.regions = [(c.R - 8#64, frameBytes + 8)]) {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q = (0, 72, 80)) {a : BitVec 64} (ha : InLim env lim a) : cellW c a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hX := frame_sub H.toHFrame (j := 72) (n := 8) (by decide) (by decide) (by decide)
  have nwX : NoWrap (c.R + 64#64) 8 := hX.1
  have eX : (c.R + 64#64).toNat = c.R.toNat - 8 + 72 := hX.2.1
  obtain rfl := hl q hq
  rw [hreg] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  dsimp only at h1 h2
  rw [e8] at h1 h2
  show InRange (c.R + 64#64) 8 a
  rw [ProverX64V3Clmul.Runtime.inRange_iff nwX, eX]
  omega

/-- **A leaf at a cut over `rs`**: the edge's check, its writes in `cellW`, `PF` carried. -/
theorem next_rs (H : OpPre c) {A B : Cut2} (hArs : A.rs = rs) (hBrs : B.rs = rs)
    (hal : B.aliases = []) (hbd : B.bounds = []) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 8 (Out c.toHCtx) NoH A (PF c) g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 [] A B 1 S lim = true)
    (hcov : (A.dirty ++ lim).all (covered [] [] A B) = true)
    (hl : ∀ q ∈ lim, q = (0, 72, 80)) :
    At2 k c.m0 8 (Out c.toHCtx) NoH B (PF c) (gOf [] (A.envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, hsame⟩ := hA.p
  have hreg : (A.envAt k g st.data).regions = [(c.R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) hArs, hg.base]
  have hw := hm.sameOutside_within hA.wf (edgeOk2_lim hok)
  refine hA.next hm hpc hok (fresh2_none (by rw [hBrs]; decide))
    (fun q hq ↦ by rw [hal] at hq; cases hq) (fun q hq ↦ by rw [hbd] at hq; cases hq)
    (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) hcov
      (ha.elim id False.elim))) ⟨hg, hm.df.trans hdf, fun p hp ↦ ?_⟩
  exact (hw p fun hq ↦ hp (inLim_cellW H hreg hl hq)).trans (hsame p hp)

/-- **A frame byte outside the handler's writes is in no dirty range** of a cut over `rs`. -/
theorem not_dirty (H : OpPre c) {env : Env}
    (hreg : env.regions = [(c.R - 8#64, frameBytes + 8)]) {p : BitVec 64}
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) (hfw : ¬ fw c p) :
    ¬ InLim env dirtyRs p := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  have hnwF : NoWrap (c.R - 8#64) (frameBytes + 8) := H.frame.noWrap
  have hpF : (c.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + (frameBytes + 8) :=
    (ProverX64V3Clmul.Runtime.inRange_iff hnwF).1 hp
  have hin : ∀ j n, 8 ≤ j → j + n ≤ frameBytes + 8 → (c.R - 8#64).toNat + j ≤ p.toNat →
      p.toNat < (c.R - 8#64).toNat + j + n → InRange (c.R + BitVec.ofNat 64 (j - 8)) n p := by
    intro j n hj hjn hlo hhi
    have e := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := c.R - 8#64) (i := j)
      (by unfold NoWrap at hnwF; omega)
    rw [sub8_add _ _ hj] at e
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; unfold NoWrap at hnwF; omega), e]
    omega
  rw [hreg] at hb
  simp only [dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb <;>
    obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
  · refine hfw (.inl ?_)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwF; omega)]
    omega
  · exact hfw (.inr ⟨(64, 8), by decide, hin 72 8 (by decide) (by decide) h1 h2⟩)
  · exact hfw (.inr ⟨(192, errBytes), by decide, hin 200 errBytes (by decide) (by decide) h1 h2⟩)
  · exact hfw (.inr ⟨(528, 4), by decide, hin 536 4 (by decide) (by decide) h1 (by omega)⟩)

/-- **The handler's end so far at a cut over `rs`**, RSP `R`. -/
theorem op_end (H : OpPre c) {B : Cut2} (hrs : B.rs = rs) (hd : B.dirty = dirtyRs)
    (hrsp : B.S.reg .rsp = some (.ptr 0 8)) (hr15 : B.S.reg .r15 = some (.var 15))
    {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 8 (Out c.toHCtx) NoH B P g st)
    (hg : Gh c g) (hdf : st.data.df = false) : OpEnd c (fw c) st.data where
  rsp := by
    show st.data.regs.get64 .rsp = _
    rw [hA.m.regs .rsp _ hrsp]
    show (B.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
    rw [base_rs (k := k) hrs, hg.base]
    exact BitVec.sub_add_cancel _ _
  df := hdf
  r15 := (hA.m.regs .r15 _ hr15).trans (hA.fixed.regs .r15)
  keep p hp hfw := hA.frame p fun h ↦ by
    have hi : (p - (c.R - 8#64)).toNat < frameBytes + 8 := hp
    have hpe : c.R - 8#64 + BitVec.ofNat 64 (p - (c.R - 8#64)).toNat = p := base_off _ _
    rcases h with h | h | h | h
    · rw [hd] at h
      exact not_dirty H (by rw [regions_rs (k := k) hrs, hg.base]) hp hfw h
    · exact h
    · exact out_frame H.toHFrame _ hi (by rw [hpe]; exact h)
    · have hm := H.frame.mapped _ hi
      rw [show (frameReg c.R).1 = c.R - 8#64 from rfl, hpe] at hm
      exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hm h

/-- An entry register's ghost at a cut. -/
theorem var_reg {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c.toHCtx) NoH B P g st) (r : Reg64) {v : Nat}
    (hv : (reg c.m0 r).toNat = v) : (B.envAt k g st.data).vars r.idx = BitVec.ofNat 64 v := by
  show g r.idx = _
  rw [hA.fixed.regs r]
  apply BitVec.eq_of_toNat_eq
  rw [show c.m0.regs.get64 r = reg c.m0 r from rfl, hv, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (hv ▸ (reg c.m0 r).isLt)]

/-- A known word of a cut's region 0 at `off + 8`, as the frame's word at `R + off`. -/
theorem frame_word {B : Cut2} (hrs : B.rs = rs) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 8 (Out c.toHCtx) NoH B P g st)
    (hg : Gh c g) {off n : Nat} {v : Sym} (hw : ⟨0, off + 8, n, v⟩ ∈ B.words) {x : Nat}
    (hx : (v.eval (B.envAt k g st.data)).toNat = x) (hxn : x < 256 ^ n) :
    WordAt st.data.dmem (c.R + BitVec.ofNat 64 off) n x := by
  refine wordAt_of_digits hxn fun i hi ↦ ?_
  have := hA.m.known ⟨0, off + 8, n, v⟩ hw i hi
  have e : (B.envAt k g st.data).base 0 + BitVec.ofNat 64 (off + 8 + i) =
      c.R + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
    rw [base_rs (k := k) hrs, hg.base, show off + 8 + i = (off + i) + 8 by omega,
      sub8_add _ _ (by omega), Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_assoc]
  rw [e] at this
  refine this.trans ?_
  rw [Sym.byteOf, hx, Nat.pow_mul]

/-- **`c = o + fp`**, both `u32`s. -/
theorem acS_eval {env : Env} {x fp : Nat} (h8 : env.vars 8 = BitVec.ofNat 64 x)
    (h30 : env.vars 30 = BitVec.ofNat 64 fp) (hx : x < 2 ^ 32) (hfp : fp < 2 ^ 32) :
    acS.eval env = BitVec.ofNat 64 (x + fp) :=
  Arith.Cells.aaS_eval h8 h30 hx hfp

end

end ProverX64V3Clmul.Execute.SegWalk.Set.Cells
