module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.Inverse.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Inverse.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Inv.Confined
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv.Edges
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv.Proof
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Inverse` handler (x86-64): the inverse's frame

The inverse (`F192::inv` inlined, `Inverse.Cuts`' `V0` to `VP`) runs as `At2` over the handler's
context `d` at the piece's entry `d.m0` (2019, `vIn`), with `fsz = 8` (ghost 17 is `R - 8`), the
word `w` the observe read and the cell `p`. Its cuts are `Arith.Back.Inv`'s, with `k`'s lane 2 in
R12 as ghost 14: the walks' fixed ghosts are those of `m0 v`, the entry's machine with R14 set to
R12 (the cuts state R14 as ghost 23 and no other register the two differ in). The callees' outer
memory is the callees' stack below the frame (`HCtx.below`, `F64::inv` writes there); the frame's
writes are `WrF` (`dirtyV`'s ranges).

- `VC`, `VC.Pre`: the piece's context and precondition (`HFrame` at the entry, the word in R13,
  R14, R12, the cell in RBX, the segment at `0(%rsp)`);
- `Gh`: the ghosts every cut keeps (`k`'s lanes, the frame's base, the segment, the cell, the
  lookup's address);
- the numbers of the frame and the stack; `wrF_fw`: the writes are the handler's `fw`;
- `entry_at`: the entry is at `V0`; `next`, `edge`: a leaf at a cut; `call`: `F64::inv`;
- `step`: the writes are a step of the machine to itself.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Inverse.VPiece

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (NoH known_of_wordAt window_iff)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv (spill1Label rsF lkW lkBytes nRed limR
  invLabel)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv.IC (regions_f base_f gOf_keep writes_of
  mask_ok lk_mem lk_mapped lk_words inv_pre gC_keep gC_rax)
open LeanVM.Parameters (E)
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)

@[expose] public section

/-- **The piece's context**: the handler's at the piece's entry `d.m0`, the word `w` the observe
read, the cell `p`. -/
structure VC where
  d : HCtx
  w : E
  p : Nat

namespace VC

/-- `k`'s word, by its lanes. -/
def kF (v : VC) : F192 := ⟨v.w.c0.lane.toBitVec, v.w.c1.lane.toBitVec, v.w.c2.lane.toBitVec⟩

/-- `m = φ(k) · φ²(k)`. -/
def mF (v : VC) : F192 := mul v.kF.frobenius v.kF.frobenius.frobenius

/-- The inverse of the norm `k · m`'s `c0`, `F64::inv`'s result. -/
def iF (v : VC) : BitVec 64 := inv64 (mul v.kF v.mF).c0

/-- `t = m · n⁻¹`, `k⁻¹`. -/
def tF (v : VC) : F192 := mulBase v.mF v.iF

/-- **The walks' entry machine**: the piece's, R14 set to R12 (ghost 14, `k`'s lane 2). -/
def m0 (v : VC) : MachineData :=
  { v.d.m0 with regs := v.d.m0.regs.set64 .r14 (reg v.d.m0 .r12) }

/-- **The piece's precondition**: the handler's frame at the entry; `k`'s lanes in R13, R14,
R12; the cell `p` in RBX; the segment at `0(%rsp)`; `F64::inv`'s stack within the callees'. -/
structure Pre [Kraken.Labels] (v : VC) : Prop extends HFrame v.d where
  stack : Field.Inv.invStack ≤ v.d.S
  r13 : reg v.d.m0 .r13 = v.w.c0.lane.toBitVec
  r14 : reg v.d.m0 .r14 = v.w.c1.lane.toBitVec
  r12 : reg v.d.m0 .r12 = v.w.c2.lane.toBitVec
  rbx : reg v.d.m0 .rbx = BitVec.ofNat 64 v.p
  segW : WordAt v.d.m0.dmem v.d.R 8 v.d.sa.toNat

/-- The frame's bytes the piece writes: `dirtyV`'s ranges from `R - 8`. -/
def WrF (v : VC) (p : BitVec 64) : Prop :=
  ∃ q ∈ dirtyV, (v.d.R - 8#64).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (v.d.R - 8#64).toNat + q.2.2

/-- **The ghosts every cut keeps.** -/
structure Gh [Kraken.Labels] (v : VC) (g : Nat → BitVec 64) : Prop where
  base : g 17 = v.d.R - 8#64
  lk : g 62 = addrOf spill1Label
  k0 : g 13 = v.kF.c0
  k1 : g 23 = v.kF.c1
  k2 : g 14 = v.kF.c2
  sa : g 20 = v.d.sa
  p : g 39 = BitVec.ofNat 64 v.p

/-- The ghosts `Gh` names. -/
def ghKeys : List Nat := [13, 14, 17, 20, 23, 39, 62]

/-- **The piece's facts at a cut**: the ghosts, the direction flag clear, the cut's own `Q`. -/
def PF [Kraken.Labels] (v : VC) (Q : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  v.Gh g ∧ d.df = false ∧ Q g d

/-- **At cut `B` of the piece**, its own facts `Q`. -/
abbrev At [Host] (k : Nat) (v : VC) (B : Cut2) (Q : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k v.m0 8 v.d.below NoH B (v.PF Q) g st

/-- Some cut `B` of the piece reached, its facts `Q`. -/
abbrev Reach [Host] (ρ : RunCfg) (k : Nat) (v : VC) (B : Cut2) (Q : (Nat → BitVec 64) → MachineData → Prop)
    (st : MachineState) : Prop :=
  Eventually ρ.tr (fun st' ↦ ∃ g, v.At k B Q g st') st

/-- Memory before `F64::inv`: the frame's writes only. -/
def MemF (v : VC) (d : MachineData) : Prop := SameOutside v.d.m0.dmem d.dmem v.WrF

/-- Memory after `F64::inv`: the frame's writes and the callees' stack. -/
def MemO (v : VC) (d : MachineData) : Prop :=
  SameOutside v.d.m0.dmem d.dmem fun p ↦ v.WrF p ∨ v.d.below p

/-- A cut's facts: memory `M`, the ghosts' values `V`. -/
abbrev Q (M : MachineData → Prop) (V : (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  M d ∧ V g

/-- **The entry's ghosts**: the fixed ones of `m0` with `fsz = 8`; the segment, `k`'s lane 1,
the cell, the lookup. -/
def gE [Kraken.Labels] (v : VC) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG v.m0 8 j
  else if j = 20 then v.d.sa else if j = 23 then v.kF.c1 else if j = 39 then BitVec.ofNat 64 v.p
  else if j = 62 then addrOf spill1Label else 0

end VC

/-- **A walk's writes within the frame's writes**: each range of `lim` in region 0, inside one
of `dirtyV`'s. -/
def LimIn (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ q.1 == 0 && dirtyV.any fun q' ↦ decide (q'.2.1 ≤ q.2.1) && decide (q.2.2 ≤ q'.2.2)

/-- The four bounds of every cut (`mkV`). -/
def bds : List (Sym × Nat) :=
  [alignFactAt 0 40 16, alignFactAt 0 56 16, alignFactAt 0 200 16, alignFact 1 16]

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {v : VC}

namespace VC

omit [Host] in
theorem m0_dmem : v.m0.dmem = v.d.m0.dmem := rfl

omit [Host] in
theorem m0_rsp : rspOf v.m0 = rspOf v.d.m0 := rfl

/-! ## The numbers -/

/-- **The numbers of the loop's RSP**: the callees' stack below it, the frame above. -/
theorem Pre.nums (P : v.Pre) :
    v.d.S + 8 ≤ v.d.R.toNat ∧ v.d.R.toNat + 8 ≤ 2 ^ 64 ∧
      (v.d.R - 8#64).toNat = v.d.R.toNat - 8 ∧ (v.d.R - 8#64).toNat + 2808 ≤ 2 ^ 64 := by
  have h1 := P.on.rt.1.1
  have h2 := P.on.rt.1.2.1
  rw [P.rsp] at h1 h2
  have e8 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (r := v.d.R) (S := 8) (by omega)
  have hnw : NoWrap (v.d.R - 8#64) 2808 := P.frame.noWrap
  exact ⟨h1, h2, e8, hnw⟩

/-- The callees' stack as numbers. -/
theorem Pre.ob_iff (P : v.Pre) {p : BitVec 64} :
    v.d.below p ↔ v.d.R.toNat - 8 - v.d.S ≤ p.toNat ∧ p.toNat < v.d.R.toNat - 8 := by
  obtain ⟨h1, h2, -, -⟩ := P.nums
  exact (window_iff (p := p) h1 h2).2.1

/-- The callees' stack of the entry as numbers. -/
theorem Pre.scratch_iff (P : v.Pre) {p : BitVec 64} :
    scratchRet v.d.m0 (v.d.S + 8) p ↔
      v.d.R.toNat - (v.d.S + 8) ≤ p.toNat ∧ p.toNat < v.d.R.toNat + 8 := by
  obtain ⟨h1, h2, -, -⟩ := P.nums
  unfold scratchRet
  rw [P.rsp]
  exact (window_iff (p := p) h1 h2).1

/-- The frame as numbers. -/
theorem Pre.frame_iff (P : v.Pre) {p : BitVec 64} :
    InRange (frameReg v.d.R).1 (frameReg v.d.R).2 p ↔
      v.d.R.toNat - 8 ≤ p.toNat ∧ p.toNat < v.d.R.toNat - 8 + 2808 := by
  obtain ⟨-, -, e8, hnw⟩ := P.nums
  show InRange (v.d.R - 8#64) 2808 p ↔ _
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, e8]

/-- The callees' stack is the entry's. -/
theorem Pre.ob_scratch (P : v.Pre) {p : BitVec 64} (h : v.d.below p) :
    scratchRet v.d.m0 (v.d.S + 8) p := by
  rw [P.ob_iff] at h
  rw [P.scratch_iff]
  omega

/-- The callees' stack is not the frame. -/
theorem Pre.ob_not_frame (P : v.Pre) {p : BitVec 64} (h : v.d.below p) :
    ¬ InRange (frameReg v.d.R).1 (frameReg v.d.R).2 p := by
  rw [P.ob_iff] at h
  rw [P.frame_iff]
  omega

/-- `WrF` is the frame. -/
theorem Pre.wrF_frame (P : v.Pre) {p : BitVec 64} (h : v.WrF p) :
    InRange (frameReg v.d.R).1 (frameReg v.d.R).2 p := by
  obtain ⟨-, -, e8, -⟩ := P.nums
  obtain ⟨q, hq, h1, h2⟩ := h
  rw [e8] at h1 h2
  have hq' : q.2.2 ≤ 224 := by
    simp only [dirtyV, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide
  exact P.frame_iff.2 ⟨by omega, by omega⟩

/-- **`WrF` is the handler's frame writes `fw`.** -/
theorem Pre.wrF_fw (P : v.Pre) {p : BitVec 64} (h : v.WrF p) : fw v.d p := by
  obtain ⟨hR, -, e8, -⟩ := P.nums
  have rng : ∀ {o n : Nat}, 0 < n → o + n ≤ 2800 → v.d.R.toNat + o ≤ p.toNat →
      p.toNat < v.d.R.toNat + o + n → InRange (v.d.R + BitVec.ofNat 64 o) n p := by
    intro o n hn hon h1 h2
    obtain ⟨hnw', he, -⟩ := FrameAddress.frame_sub P.toHFrame (j := o + 8) (n := n) (by omega)
      (by unfold frameRegBytes; omega) hn
    rw [Nat.add_sub_cancel] at hnw' he
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw', he]
    omega
  obtain ⟨q, hq, h1, h2⟩ := h
  simp only [dirtyV, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> dsimp only at h1 h2 <;> rw [e8] at h1 h2
  · refine .inl ?_
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e8]
    omega
  · by_cases h40 : p.toNat < v.d.R.toNat + 40
    · exact .inr ⟨(32, 8), by simp [fwRs], rng (by decide) (by decide) (by omega) (by omega)⟩
    · by_cases h48 : p.toNat < v.d.R.toNat + 48
      · exact .inr ⟨(40, 8), by simp [fwRs], rng (by decide) (by decide) (by omega) (by omega)⟩
      · exact .inr ⟨(48, 16), by simp [fwRs], rng (by decide) (by decide) (by omega) (by omega)⟩
  · exact .inr ⟨(192, errBytes), by simp [fwRs], rng (by decide) (by decide) (by omega)
      (by simp only [errBytes]; omega)⟩

/-! ## The lookup and the bounds -/

/-- **The lookup**: its bytes, 16-aligned, not wrapping, apart from the frame and from the
callees' stack. -/
theorem Pre.lk_facts (P : v.Pre) :
    BytesAt v.d.m0.dmem (addrOf spill1Label) lkBytes ∧ (addrOf spill1Label).toNat % 16 = 0 ∧
      NoWrap (addrOf spill1Label) 16 ∧ Apart (v.d.R - 8#64) 2808 (addrOf spill1Label) 16 ∧
      Apart (addrOf spill1Label) 16 (rspOf v.d.m0 - BitVec.ofNat 64 (v.d.S + 8))
        (v.d.S + 8 + 8) := by
  obtain ⟨hpa, hca⟩ := P.on.segConsts
  obtain ⟨hb, hal⟩ := hpa (spill1Label, lkBytes) (by simp [SegWalk.segConsts, spill1Label, lkBytes])
  obtain ⟨⟨hnw, hst, -⟩, -⟩ := hca _ lk_mem
  exact ⟨hb, hal, hnw, (P.frame.segConsts _ lk_mem).symm, hst⟩

/-- `R - 8 + o` is 16-aligned for `o ≡ 8`. -/
theorem Pre.align8 (P : v.Pre) {o : Nat} (ho : 8 ≤ o) (ho' : o < 2808) (h8 : o % 16 = 8) :
    (v.d.R - 8#64 + BitVec.ofInt 64 (o : Int)).toNat % 16 = 0 := by
  obtain ⟨hR, -, e8, hnw⟩ := P.nums
  have hal := P.align
  rw [BitVec.ofInt_natCast, toNat_add_of_lt (by omega), e8]
  omega

/-- **The bounds of a cut.** -/
theorem Pre.bounds_ok (P : v.Pre) {env : Env} (hb : env.base 0 = v.d.R - 8#64)
    (hb1 : env.base 1 = addrOf spill1Label) : ∀ q ∈ bds, (q.1.eval env).toNat < q.2 := by
  have hlk := P.lk_facts.2.1
  intro q hq
  simp only [bds, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact mask_ok _ (by show (env.base 0 + BitVec.ofInt 64 ((40 : Nat) : Int)).toNat % 16 = 0
                        rw [hb]; exact P.align8 (by decide) (by decide) rfl)
  · exact mask_ok _ (by show (env.base 0 + BitVec.ofInt 64 ((56 : Nat) : Int)).toNat % 16 = 0
                        rw [hb]; exact P.align8 (by decide) (by decide) rfl)
  · exact mask_ok _ (by show (env.base 0 + BitVec.ofInt 64 ((200 : Nat) : Int)).toNat % 16 = 0
                        rw [hb]; exact P.align8 (by decide) (by decide) rfl)
  · exact mask_ok _ (by show (env.base 1 + BitVec.ofInt 64 ((0 : Nat) : Int)).toNat % 16 = 0
                        rw [hb1, show BitVec.ofInt 64 ((0 : Nat) : Int) = 0#64 from rfl,
                          BitVec.add_zero]
                        exact hlk)

/-! ## The cuts' environments -/

/-- **A cut's environment is well formed**, its frame and lookup mapped. -/
theorem Pre.wf (P : v.Pre) {B : Cut2} (hrs : B.rs = rsF) (hro : B.ro = [1])
    {g : Nat → BitVec 64} (hg : v.Gh g) {d : MachineData}
    (hmF : Mapped d.dmem (v.d.R - 8#64) 2808) (hmL : Mapped d.dmem (addrOf spill1Label) 16) :
    (B.envAt k g d).WFRo := by
  have hreg := regions_f (k := k) hrs (g := g) (d := d)
  rw [hg.base, hg.lk] at hreg
  obtain ⟨-, -, hlnw, hFL, -⟩ := P.lk_facts
  refine Env.wf_of_ro (by rw [hreg]; exact ⟨⟨hmF, P.frame.noWrap⟩, ⟨hmL, hlnw⟩, trivial⟩) ?_
  intro r' r'' b b' n n' hr hne h1 h2
  rw [hreg] at h1 h2
  have hr1 : r' < 2 := (List.getElem?_eq_some_iff.mp h1).1
  have hr2 : r'' < 2 := (List.getElem?_eq_some_iff.mp h2).1
  have hro' : r' ∉ [1] := by rw [← hro]; exact hr
  interval_cases r' <;> interval_cases r'' <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at h1 h2 <;> obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
  all_goals first | exact absurd rfl hne | exact hFL | exact absurd (List.mem_singleton_self _) hro'

/-- **The callees' stack is apart from the cut's regions**: neither the frame nor the lookup. -/
theorem Pre.outer (P : v.Pre) {B : Cut2} (hrs : B.rs = rsF) {g : Nat → BitVec 64} (hg : v.Gh g)
    {r' : Nat} {b : BitVec 64} {n : Nat} (hb : (B.regions g)[r']? = some (b, n)) :
    ∀ i < n, ¬ v.d.below (b + BitVec.ofNat 64 i) := by
  have hreg : B.regions g = [(v.d.R - 8#64, 2808), (addrOf spill1Label, 16)] := by
    simp [Cut.regions, hrs, rsF, hg.base, hg.lk]
  rw [hreg] at hb
  have hr : r' < 2 := (List.getElem?_eq_some_iff.mp hb).1
  intro i hi ho
  interval_cases r' <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
  · exact P.ob_not_frame ho (inRange_off0 hi)
  · obtain ⟨-, -, hlnw, -, hst⟩ := P.lk_facts
    exact not_inRange_of_apart' hlnw (ProverX64V3Clmul.Execute.SegWalk.stack_noWrap P.on.rt.1) hst
      (inRange_off0 hi) (P.ob_scratch ho)

/-- **A cut of the piece is within the run's bytes**: the frame, and the lookup, which the code only reads. -/
theorem cut_in (h : On ρ k v.d) {B : Cut2} (hrs : B.rs = rsF) (hro : 1 ∈ B.ro) {g : Nat → BitVec 64} (hg : v.Gh g) (d : DataMem) : B.In (ρ.Rd d) (ρ.Wr d) g :=
  cut_regs (l := [(v.d.R - 8#64, 2808), (addrOf spill1Label, 16)]) (m := v.d.m0) (by rw [regions_f hrs, hg.base, hg.lk])
    ⟨(h.frameR d).reg, Reads.reg (fun _ _ hq ↦ h.hin.pools _ _ ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ lk_mem), hq⟩) hro, trivial⟩

/-! ## The entry -/

theorem gE_fixed (v : VC) : Fixed v.m0 8 v.gE where
  regs rr := by
    have : rr.idx < 18 := by cases rr <;> decide
    simp only [VC.gE, this, ↓reduceIte]
    exact fixedG_reg v.m0 8 rr
  ret := by simp [VC.gE, fixedG]
  base := by simp [VC.gE, fixedG]

theorem Pre.gE_gh (P : v.Pre) : v.Gh v.gE where
  base := by
    show fixedG v.m0 8 17 = _
    simp [fixedG, m0_rsp, P.rsp]
  lk := rfl
  k0 := by
    show fixedG v.m0 8 Reg64.r13.idx = _
    rw [fixedG_reg]; exact P.r13
  k1 := rfl
  k2 := by
    show fixedG v.m0 8 Reg64.r14.idx = _
    rw [fixedG_reg]; exact P.r12
  sa := rfl
  p := rfl

/-- **The entry's state matches the cut `V0`.** -/
theorem Pre.entry_match (P : v.Pre) : Match (V0.envAt k v.gE v.d.m0) V0.S v.d.m0 := by
  have hg := P.gE_gh
  have hfx := gE_fixed v
  obtain ⟨b0, b1⟩ := base_f (k := k) (B := V0) rfl (g := v.gE) (d := v.d.m0)
  rw [hg.base] at b0
  rw [hg.lk] at b1
  have hlb := P.lk_facts.1
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ P.bounds_ok b0 b1 p hp)
  · simp only [V0, mkV, kR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf v.d.m0 = (V0.envAt k _ v.d.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, P.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show reg v.d.m0 .rbx = v.gE 39
      exact P.rbx
    · exact (hfx.regs .r13).symm
    · show reg v.d.m0 .r14 = v.gE 23
      exact P.r14
    · show reg v.d.m0 .r12 = v.gE Reg64.r14.idx
      exact (hfx.regs .r14).symm
    · exact (hfx.regs .r15).symm
  · change v.d.m0.dmem.get? ((V0.envAt k _ v.d.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (V0.envAt k _ v.d.m0)) i)
    simp only [V0, mkV, lkW, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact P.segW)) ?_ i hi
      show (v.gE 20).toNat = _
      rfl
    · rw [b1]; exact lk_words hlb 0 gSpillLo (.inl ⟨rfl, rfl⟩) i hi
    · rw [b1]; exact lk_words hlb 8 gSpillHi (.inr ⟨rfl, rfl⟩) i hi
  · simp only [V0, mkV, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact b1

/-- **The entry is at the cut `V0`.** -/
theorem Pre.entry_at (P : v.Pre) :
    v.At k V0 (Q v.MemF fun _ ↦ True) v.gE ⟨v.d.m0, Host.addrOf (k + 2019)⟩ where
  pc := rfl
  fixed := gE_fixed v
  wf := P.wf rfl rfl P.gE_gh P.frame.mapped (lk_mapped P.lk_facts.1)
  m := P.entry_match
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer _ _ _ hb _ := P.outer rfl P.gE_gh hb
  born r hr := by cases hr
  p := ⟨P.gE_gh, P.on.df.df, fun _ _ ↦ rfl, trivial⟩

/-! ## A leaf at a cut -/

/-- **The ghosts across an edge** whose `σ` keeps `Gh`'s. -/
theorem gh_of {σ : List (Nat × Sym)} (hσ : ghKeys.all (fun j ↦ σ.lookup j == none) = true)
    {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hg : v.Gh g) :
    v.Gh (gOf σ (A.envAt k g d)) := by
  simp only [ghKeys, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at hσ
  obtain ⟨h13, h14, h17, h20, h23, h39, h62⟩ := hσ
  exact ⟨(gOf_keep h17).trans hg.base, (gOf_keep h62).trans hg.lk, (gOf_keep h13).trans hg.k0,
    (gOf_keep h23).trans hg.k1, (gOf_keep h14).trans hg.k2, (gOf_keep h20).trans hg.sa,
    (gOf_keep h39).trans hg.p⟩

/-- **A leaf at a cut**: the edge's check, the dirty ranges covered, the cut's own facts `Q'`. -/
theorem Pre.next (P : v.Pre) {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : v.At k A Q g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 2 S lim = true)
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hBrs : B.rs = rsF) (hBb : B.bounds = bds) (hBal : B.aliases = [])
    (hσ : ghKeys.all (fun j ↦ σ.lookup j == none) = true)
    (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    v.At k B Q' (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, -⟩ := hA.p
  have hg' := gh_of (k := k) (A := A) (d := st.data) hσ hg
  obtain ⟨b0, b1⟩ := base_f (k := k) hBrs (g := gOf σ (A.envAt k g st.data)) (d := st'.data)
  refine hA.next hm hpc hok (fresh2_none (by rw [hBrs]; exact le_refl _))
    (fun q hq ↦ by rw [hBal] at hq; cases hq)
    (by rw [hBb]; exact P.bounds_ok (b0.trans hg'.base) (b1.trans hg'.lk))
    (fun a ha ↦ ?_) ⟨hg', hm.df.trans hdf, hQ⟩
  rcases ha with ha | ha
  · exact .inl (covered_all (σ := σ) (ex := []) (fun _ _ ↦ rfl) hcov ha)
  · exact .inr ha

/-- **The walks' writes**: within ranges of `dirtyV`, they are `WrF`'s. -/
theorem mem_edge {A : Cut2} {g : Nat → BitVec 64} {st : MachineState} {d' : MachineData}
    (hg : v.Gh g) (hrs : A.rs = rsF) {S : SState} (hm : Match (A.envAt k g st.data) S d')
    (hwf : (A.envAt k g st.data).WFRo) {lim : List (Nat × Nat × Nat)}
    (hlim : writesWithin S lim = true) (hsub : LimIn lim = true) :
    SameOutside st.data.dmem d'.dmem v.WrF := by
  refine (hm.sameOutside_within hwf hlim).mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
  have hq' := List.all_eq_true.1 hsub q hq
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at hq'
  obtain ⟨hr0, q', hq'', hlo, hhi⟩ := hq'
  rw [hr0, regions_f (k := k) hrs, hg.base] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  exact ⟨q', hq'', by omega, by omega⟩

omit [Host] in
/-- `MemF` across the frame's writes. -/
theorem memF_step {d d' : MachineData} (h : v.MemF d) (h' : SameOutside d.dmem d'.dmem v.WrF) :
    v.MemF d' := fun p hp ↦ (h' p hp).trans (h p hp)

omit [Host] in
/-- `MemO` across the frame's writes. -/
theorem memO_step {d d' : MachineData} (h : v.MemO d) (h' : SameOutside d.dmem d'.dmem v.WrF) :
    v.MemO d' := fun p hp ↦ (h' p fun h ↦ hp (.inl h)).trans (h p hp)

/-- **A walk with one leaf, at the next cut**: the edge's check, its writes in `dirtyV`, memory
`M` kept by the frame's writes, the ghosts' values `V` to `V'`. -/
theorem Pre.edge (P : v.Pre) (hp : On ρ k v.d) {A B : Cut2} {M : MachineData → Prop}
    {V V' : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : v.At k A (Q M V) g st) {cs : List (SBool × Bool)} {S : SState}
    (hw : run code jtV [B.i] A.i A.S = some [⟨cs, S, .at B.i⟩])
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 2 S lim = true)
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true) (hArs : A.rs = rsF)
    (hBrs : B.rs = rsF) (hBb : B.bounds = bds) (hBal : B.aliases = [])
    (hlim : LimIn lim = true) (hσ : ghKeys.all (fun j ↦ σ.lookup j == none) = true)
    (hM : ∀ d d', M d → SameOutside d.dmem d'.dmem v.WrF → M d')
    (hV : ∀ d, v.Gh g → V g → V' (gOf σ (A.envAt k g d))) (hro : 1 ∈ A.ro := by decide) :
    v.Reach ρ k B (Q M V') st := by
  refine hp.walk hA (cut_in hp hArs hro hA.p.1 _) hw ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hg, -, hM0, hv⟩ := hA.p
  exact .done _ ⟨_, P.next hA hm hpc hok hcov hBrs hBb hBal hσ
    ⟨hM _ _ hM0 (mem_edge hg hArs hm hA.wf (writes_of hok) hlim), hV _ hg hv⟩⟩

/-! ## `F64::inv` -/

/-- `F64::inv`'s stack below `R - 8` lies in the callees' stack. -/
theorem Pre.inv_stack (P : v.Pre) {d : MachineData} (hr : rspOf d = v.d.R - 8#64)
    {p : BitVec 64}
    (h : InRange (rspOf d - BitVec.ofNat 64 Field.Inv.invStack) Field.Inv.invStack p) :
    v.d.below p := by
  obtain ⟨h1, h2, e8, -⟩ := P.nums
  have hS := P.stack
  have e : (rspOf d - BitVec.ofNat 64 Field.Inv.invStack).toNat =
      v.d.R.toNat - 8 - Field.Inv.invStack := by
    rw [hr, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at h
  rw [P.ob_iff]
  omega

/-- **The call of `F64::inv`**: from `A2` with memory `MemF`, the cut `VF` with memory `MemO`,
RAX `F64::inv` of the leaf's RDI (`nRed`), the ghosts' values `V` kept. -/
theorem Pre.call (P : v.Pre) (hp : On ρ k v.d)
    (hInv : InvE ρ)
    {V V' : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : v.At k A2 (Q v.MemF V) g st)
    (hV : ∀ d (g' : Nat → BitVec 64), v.Gh g → V g → (∀ j, j ≠ 47 → g' j = g j) →
      g' 47 = inv64 (nRed.eval (A2.envAt k g d)) → V' g') :
    v.Reach ρ k VF (Q v.MemO V') st := by
  refine hp.walk hA (cut_in hp rfl (by decide) hA.p.1 _) wA2 ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hok, hcov, hrdi, hrsp⟩ := ok_call
  obtain ⟨hg, hdf, hM, hv⟩ := hA.p
  obtain ⟨b0, b1⟩ := base_f (k := k) (B := A2) rfl (g := g) (d := st.data)
  have hr1 : rspOf st1.data = v.d.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (A2.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [b0, hg.base, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  -- The walk to the call: the return slot, in the frame.
  have hw1 : SameOutside st.data.dmem st1.data.dmem v.WrF :=
    mem_edge hg rfl hm hA.wf (by simp only [callOk2, Bool.and_eq_true] at hok; exact hok.1.1.1.1.2)
      (by decide)
  have hM1 : v.MemF st1.data := memF_step hM hw1
  have hk1 : Kept v.d.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  have SC : SegCallPre v.d.rt v.d.S v.d.σ v.d.sa v.d.h v.d.s v.d.pg v.d.pgt v.d.ga v.d.n v.d.gh
      v.d.tb st1.data :=
    SegOn.call P.on P.frame P.rsp P.align hr1 hdf1 hk1 fun p hp ↦
      hM1 p fun hw ↦ hp (P.wrF_frame hw)
  refine (At2.callR hA (Rc := v.d.below) hm hpc hInv ⟨inv_pre SC P.stack, hp.hin.invIn hr1 SC.rt.1 P.stack⟩ rfl hok
    fun st2 hq ↦ ?_).monoR fun st2 h ↦ ⟨_, h⟩
  obtain ⟨hrax, hsame, hsv, hdf2⟩ := hq
  have hsame' : SameOutside st1.data.dmem st2.data.dmem v.d.below := fun p hp ↦
    hsame p fun h ↦ hp (P.inv_stack hr1 h)
  obtain ⟨c0, c1⟩ := base_f (k := k) (B := VF) rfl
    (g := gC [] [(.rax, 47)] [] (A2.envAt k g st.data) st2.data) (d := st2.data)
  have hne : ∀ j ∈ ghKeys, j ≠ 47 := by decide
  have hk : ∀ j ∈ ghKeys, gC [] [(.rax, 47)] [] (A2.envAt k g st.data) st2.data j = g j :=
    fun j hj ↦ gC_keep (hne j hj)
  have hg' : v.Gh (gC [] [(.rax, 47)] [] (A2.envAt k g st.data) st2.data) :=
    ⟨(hk 17 (by decide)).trans hg.base, (hk 62 (by decide)).trans hg.lk,
      (hk 13 (by decide)).trans hg.k0, (hk 23 (by decide)).trans hg.k1,
      (hk 14 (by decide)).trans hg.k2, (hk 20 (by decide)).trans hg.sa,
      (hk 39 (by decide)).trans hg.p⟩
  have hbd := P.bounds_ok (c0.trans hg'.base) (c1.trans hg'.lk)
  refine ⟨⟨fun a ha ↦ hsame' a fun h ↦ ha (.inr (.inl h)), fun a h ↦ .inl h,
      fun r' b n hb i hi ↦ P.outer (B := A2) rfl hg hb i hi, hsv.2, hsv.1⟩,
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (B := VF) (by decide),
    fun q hq ↦ absurd hq List.not_mem_nil, hbd,
    fun a ha ↦ .inl (covered_all (gC_gok [] [(.rax, 47)] [] _ _) hcov (ha.elim id False.elim)),
    hg', hdf2.trans hdf1,
    fun p hp ↦ (hsame' p fun h ↦ hp (.inr h)).trans (hM1 p fun h ↦ hp (.inl h)),
    hV st.data _ hg hv (fun j hj ↦ gC_keep hj) ?_⟩
  rw [gC_rax]
  exact hrax.trans (congrArg inv64 (hm.regs .rdi _ hrdi))

/-! ## The step -/

/-- **The piece's memory effect is a step** of the machine to itself: the frame's writes and
`F64::inv`'s stack. -/
theorem Pre.step (P : v.Pre) {d : MachineData} (hk : Kept v.d.m0.dmem d.dmem) (hw : v.MemO d) :
    SegStep v.d.rt (v.d.S + 8) v.d.σ v.d.sa v.d.h v.d.s v.d.pg v.d.pgt v.d.ga v.d.n v.d.gh v.d.tb
      v.d.W v.d.σ v.d.h v.d.s v.d.tb v.d.m0 d := by
  have O := P.on
  refine SegStep.of_writes (X := fun p ↦ v.WrF p ∨ v.d.below p) O.rt.2.1 O.rt.2.2.1
    O.rt.2.2.2.2.1 O.held.live hk hw (fun p hp ↦ .inr ?_) (fun p hp ↦ ?_)
    (fun l hl i hi hp ↦ ?_) (O.held.agree hk fun p hp ↦ hw p fun hx ↦ ?_) rfl
    (fun p hp ↦ ?_)
  · rcases hp with hp | hp
    · exact .inr (P.wrF_frame hp)
    · exact .inl (P.ob_scratch hp)
  · rcases hp with hp | hp
    · exact P.frame.notOwned p ⟨_, List.mem_singleton_self _, P.wrF_frame hp⟩
    · exact O.rt.2.2.2.1 p (P.ob_scratch hp)
  · rcases hp with hp | hp
    · exact P.frame.got l hl i hi (P.wrF_frame hp)
    · exact O.rt.2.2.2.2.2 l hl i hi (P.ob_scratch hp)
  · rcases hx with hx | hx
    · exact foot_not_frame O.held P.frame hp (P.wrF_frame hx)
    · exact (O.foot hp).2.1 (P.ob_scratch hx)
  · rcases hp with hp | hp
    · exact mapped_byte P.frame.mapped (P.wrF_frame hp)
    · exact mapped_byte O.rt.1.2.2 (P.ob_scratch hp)

end VC

end

end ProverX64V3Clmul.Execute.SegWalk.Inverse.VPiece
