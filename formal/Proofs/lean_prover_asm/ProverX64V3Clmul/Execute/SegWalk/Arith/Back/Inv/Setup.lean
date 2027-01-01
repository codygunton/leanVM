module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv.Value
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Call
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Inv.Confined
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: the quotient's frame

The quotient's cuts (`Inv.Cuts`) run as `At2` over the piece's entry `m` (`InvPre`), with
`fsz = 8` (ghost 17 is `R - 8`). The callees' outer memory is `Ob`, the callees' stack below the
frame (`F64::inv` writes there); the frame's writes are `WrF` (`dirtyRs`' ranges).

- `IC`, `IC.Pre`: the piece's context and precondition, `Mid`'s witnesses at `m`;
- `Gh`: the ghosts every cut keeps (`k`'s and `c`'s lanes, `a`'s state code, the frame's base,
  the lookup's address);
- `IC.At`: at a cut, the ghosts, the direction flag and the cut's own facts;
- the numbers of the frame and the stack (`nums`, `wrF_iff`, `ob_iff`);
- `entry_at`: the entry is at `E`; `next`: a leaf at a cut; `mem_edge`: the walks' writes.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (NoH known_of_wordAt toNat_ofNat_of_wordAt
  window_iff)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_sub_of_le toNat_add_of_lt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)

@[expose] public section

/-- **The piece's context**: the handler's, the cells, the machine `s` at the piece's entry `m`,
`a`'s written bit `ha`, `k`'s and `c`'s words, `a`'s state code `b`; `Mid`'s runtime `σ`, tables
`h` and `TABLE` `tb` at `m`. -/
structure IC where
  c : OpCtx
  aa : Nat
  ab : Nat
  ac : Nat
  s : SegMem GPow
  ha : Bool
  vk : LeanVM.Parameters.E
  vc : LeanVM.Parameters.E
  m : MachineData
  b : Nat
  σ : RtState
  h : SegHdrs
  tb : Option GPowHdr

namespace IC

/-- **The piece's precondition**: `InvPre` at `m`, `Mid`'s witnesses, `a`'s state code, the stack
`F64::inv` needs. -/
structure Pre [Kraken.Labels] (r : IC) : Prop where
  op : OpPre r.c
  pre : InvPre r.c r.aa r.ab r.ac r.s r.ha r.vk r.vc r.m
  stack : Field.Inv.invStack ≤ r.c.S
  codeW : WordAt r.m.dmem (r.c.R + 64#64) 1 r.b
  state : r.b = 2 ↔ r.ha = true
  step : SegStep r.c.rt (r.c.S + 8) r.c.σ r.c.sa r.c.h r.c.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh
    r.c.tb r.c.W r.σ r.h r.s r.tb r.c.m0 r.m
  rows : RowsAt r.σ r.m.dmem r.c.R r.s.seg r.c.rs
  on : SegOn r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb r.m
  fr : FrameOk r.σ r.m.dmem r.c.R r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
  lk : ∀ l ∈ lookupLabels, OffTable r.tb [(addrOf l, 16)]
  off : RowsOff r.c r.h r.s r.tb

/-- The callees' stack below the frame: `S` bytes below `R - 8`. -/
def Ob (r : IC) (p : BitVec 64) : Prop := InRange (r.c.R - 8#64 - BitVec.ofNat 64 r.c.S) r.c.S p

/-- The frame's bytes the piece writes: `dirtyRs`' ranges from `R - 8`. -/
def WrF (r : IC) (p : BitVec 64) : Prop :=
  ∃ q ∈ dirtyRs, (r.c.R - 8#64).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (r.c.R - 8#64).toNat + q.2.2

/-- `k`'s word, by its lanes. -/
def kF (r : IC) : F192 := ⟨r.vk.c0.lane.toBitVec, r.vk.c1.lane.toBitVec, r.vk.c2.lane.toBitVec⟩

/-- `c`'s word, by its lanes. -/
def cF (r : IC) : F192 := ⟨r.vc.c0.lane.toBitVec, r.vc.c1.lane.toBitVec, r.vc.c2.lane.toBitVec⟩

/-- `m = φ(k) · φ²(k)`. -/
def mF (r : IC) : F192 := mul r.kF.frobenius r.kF.frobenius.frobenius

/-- The inverse of the norm `k · m`'s `c0`, `F64::inv`'s result. -/
def iF (r : IC) : BitVec 64 := inv64 (mul r.kF r.mF).c0

/-- `t = m · n⁻¹`. -/
def tF (r : IC) : F192 := mulBase r.mF r.iF

/-- The quotient `c · t`. -/
def qF (r : IC) : F192 := mul r.cF r.tF

/-- **The ghosts every cut keeps.** -/
structure Gh [Kraken.Labels] (r : IC) (g : Nat → BitVec 64) : Prop where
  base : g 17 = r.c.R - 8#64
  lk : g 62 = addrOf spill1Label
  k0 : g 13 = r.kF.c0
  k1 : g 23 = r.kF.c1
  k2 : g 14 = r.kF.c2
  c : f3 g 40 41 42 = r.cF
  code : g 43 = BitVec.ofNat 64 r.b

/-- The ghosts `Gh` names. -/
def ghKeys : List Nat := [13, 14, 17, 23, 40, 41, 42, 43, 62]

/-- **The piece's facts at a cut**: the ghosts, the direction flag clear, the cut's own `Q`. -/
def PF [Kraken.Labels] (r : IC) (Q : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Gh g ∧ d.df = false ∧ Q g d

/-- **At cut `B` of the piece**, its own facts `Q`. -/
abbrev At [Host] (k : Nat) (r : IC) (B : Cut2) (Q : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k r.m 8 r.Ob NoH B (r.PF Q) g st

/-- Some cut `B` of the piece reached, its facts `Q`. -/
abbrev Reach [Host] (ρ : RunCfg) (k : Nat) (r : IC) (B : Cut2) (Q : (Nat → BitVec 64) → MachineData → Prop)
    (st : MachineState) : Prop :=
  Eventually ρ.tr (fun st' ↦ ∃ g, r.At k B Q g st') st

/-- Memory before `F64::inv`: the frame's writes only. -/
def MemF (r : IC) (d : MachineData) : Prop := SameOutside r.m.dmem d.dmem r.WrF

/-- Memory after `F64::inv`: the frame's writes and the callees' stack. -/
def MemO (r : IC) (d : MachineData) : Prop := SameOutside r.m.dmem d.dmem fun p ↦ r.WrF p ∨ r.Ob p

/-- EBX's ghost, the cell `t`. -/
def T39 (r : IC) (g : Nat → BitVec 64) : Prop := (g 39).toNat = cellT r.ha r.aa r.ab

/-- A cut's facts: memory `M`, the ghosts' values `V`. -/
abbrev Q (M : MachineData → Prop) (V : (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  M d ∧ V g

/-- **The entry's ghosts**: the fixed ones of `m` with `fsz = 8`; `k`'s lane 1, `c`'s lanes,
`a`'s state code, the lookup. -/
def gE [Kraken.Labels] (r : IC) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG r.m 8 j
  else if j = 23 then r.kF.c1 else if j = 40 then r.cF.c0 else if j = 41 then r.cF.c1
  else if j = 42 then r.cF.c2 else if j = 43 then BitVec.ofNat 64 r.b
  else if j = 62 then addrOf spill1Label else 0

end IC

/-- The five bounds of every cut (`mk`). -/
def bds : List (Sym × Nat) :=
  [alignFactAt 0 72 16, alignFactAt 0 152 16, alignFactAt 0 168 16, alignFactAt 0 200 16,
    alignFact 1 16]

/-- The lookup's bytes (`segConsts`'). -/
def lkBytes : List UInt8 := [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : IC}

namespace IC

/-! ## The numbers -/

/-- **The numbers of the loop's RSP**: the callees' stack below it, the frame above. -/
theorem Pre.nums (P : r.Pre) :
    r.c.S + 8 ≤ r.c.R.toNat ∧ r.c.R.toNat + 8 ≤ 2 ^ 64 ∧ (r.c.R - 8#64).toNat = r.c.R.toNat - 8 ∧
      (r.c.R - 8#64).toNat + 2808 ≤ 2 ^ 64 := by
  have h1 := P.on.rt.1.1
  have h2 := P.on.rt.1.2.1
  rw [P.pre.rsp] at h1 h2
  have e8 := toNat_sub_of_le (r := r.c.R) (S := 8) (by omega)
  have hnw : NoWrap (r.c.R - 8#64) 2808 := P.fr.noWrap
  exact ⟨h1, h2, e8, hnw⟩

/-- `Ob` as numbers. -/
theorem Pre.ob_iff (P : r.Pre) {p : BitVec 64} :
    r.Ob p ↔ r.c.R.toNat - 8 - r.c.S ≤ p.toNat ∧ p.toNat < r.c.R.toNat - 8 := by
  obtain ⟨h1, h2, -, -⟩ := P.nums
  exact (window_iff (p := p) h1 h2).2.1

/-- The callees' stack of the piece's entry as numbers. -/
theorem Pre.scratch_iff (P : r.Pre) {p : BitVec 64} :
    scratchRet r.m (r.c.S + 8) p ↔ r.c.R.toNat - (r.c.S + 8) ≤ p.toNat ∧ p.toNat < r.c.R.toNat + 8 := by
  obtain ⟨h1, h2, -, -⟩ := P.nums
  unfold scratchRet
  rw [P.pre.rsp]
  exact (window_iff (p := p) h1 h2).1

/-- The callees' stack of the handler's entry as numbers. -/
theorem Pre.scratch0_iff (P : r.Pre) {p : BitVec 64} :
    scratchRet r.c.m0 (r.c.S + 8) p ↔
      r.c.R.toNat - (r.c.S + 8) ≤ p.toNat ∧ p.toNat < r.c.R.toNat + 8 := by
  obtain ⟨h1, h2, -, -⟩ := P.nums
  unfold scratchRet
  rw [P.op.rsp]
  exact (window_iff (p := p) h1 h2).1

/-- The frame as numbers. -/
theorem Pre.frame_iff (P : r.Pre) {p : BitVec 64} :
    InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ↔
      r.c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < r.c.R.toNat - 8 + 2808 := by
  obtain ⟨-, -, e8, hnw⟩ := P.nums
  show InRange (r.c.R - 8#64) 2808 p ↔ _
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, e8]

/-- `Ob` is the callees' stack of the piece's entry. -/
theorem Pre.ob_scratch (P : r.Pre) {p : BitVec 64} (h : r.Ob p) : scratchRet r.m (r.c.S + 8) p := by
  rw [P.ob_iff] at h
  rw [P.scratch_iff]
  omega

/-- `Ob` is the callees' stack of the handler's entry. -/
theorem Pre.ob_scratch0 (P : r.Pre) {p : BitVec 64} (h : r.Ob p) :
    scratchRet r.c.m0 (r.c.S + 8) p := by
  rw [P.ob_iff] at h
  rw [P.scratch0_iff]
  omega

/-- `Ob` is not the frame. -/
theorem Pre.ob_not_frame (P : r.Pre) {p : BitVec 64} (h : r.Ob p) :
    ¬ InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p := by
  rw [P.ob_iff] at h
  rw [P.frame_iff]
  omega

/-- `WrF` is the frame, off the rows' area. -/
theorem Pre.wrF_frame (P : r.Pre) {p : BitVec 64} (h : r.WrF p) :
    InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ∧ ¬ rowsArea r.c.R p := by
  obtain ⟨hR, -, e8, hnw⟩ := P.nums
  have hR8 : 8 ≤ r.c.R.toNat := by omega
  obtain ⟨q, hq, h1, h2⟩ := h
  rw [e8] at h1 h2
  have hq' : q.2.2 ≤ 216 := by
    simp only [dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  refine ⟨P.frame_iff.2 ⟨by omega, by omega⟩, fun ha ↦ ?_⟩
  have e : (r.c.R + 1152#64).toNat = r.c.R.toNat + 1152 := by
    rw [show (1152#64 : BitVec 64) = BitVec.ofNat 64 1152 from rfl]
    exact toNat_add_of_lt (by omega)
  have ha := rowsArea_wide ha
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at ha
  omega

/-- `WrF` is the handler's frame writes `fw`. -/
theorem Pre.wrF_fw (P : r.Pre) {p : BitVec 64} (h : r.WrF p) : fw r.c p := by
  obtain ⟨hR, -, e8, hnw⟩ := P.nums
  have hR8 : 8 ≤ r.c.R.toNat := by omega
  have HF := P.op.toHFrame
  obtain ⟨q, hq, h1, h2⟩ := h
  simp only [dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
  have rng : ∀ {o n : Nat}, 0 < n → o + n ≤ 2800 → r.c.R.toNat + o ≤ p.toNat →
      p.toNat < r.c.R.toNat + o + n → InRange (r.c.R + BitVec.ofNat 64 o) n p := fun hn hon h1 h2 ↦ by
    obtain ⟨hnw', he, -⟩ := frame_range HF hn hon
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw', he]
    omega
  rcases hq with rfl | rfl | rfl | rfl <;> dsimp only at h1 h2 <;> rw [e8] at h1 h2
  · refine .inl ?_
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e8]
    omega
  · exact .inr ⟨(64, 16), by simp, rng (by decide) (by decide) (by omega) (by omega)⟩
  · exact .inr ⟨(144, 32), by simp, rng (by decide) (by decide) (by omega) (by omega)⟩
  · exact .inr ⟨(192, errBytes), by simp, rng (by decide) (by decide) (by omega)
      (by simp only [errBytes]; omega)⟩

/-- A word of the frame at `R + o` outside the piece's writes, kept. -/
theorem Pre.word_kept (P : r.Pre) {d d' : DataMem} (hs : SameOutside d d' fun p ↦ r.WrF p ∨ r.Ob p)
    {o n v : Nat} (hn : 0 < n) (hon : o + n ≤ 2800)
    (hsep : o + n ≤ 64 ∨ (80 ≤ o ∧ o + n ≤ 144) ∨ (160 ≤ o ∧ o + n ≤ 192) ∨ 208 ≤ o)
    (hw : WordAt d (r.c.R + BitVec.ofNat 64 o) n v) : WordAt d' (r.c.R + BitVec.ofNat 64 o) n v := by
  obtain ⟨hR, -, e8, -⟩ := P.nums
  have hR8 : 8 ≤ r.c.R.toNat := by omega
  have HF := P.op.toHFrame
  refine hw.of_agree fun i hi ↦ hs _ fun hx ↦ ?_
  have hin := frame_in HF hn hon (inRange_off0 (b := r.c.R + BitVec.ofNat 64 o) hi)
  rcases hx with ⟨q, hq, h1, h2⟩ | hx
  · rw [e8] at h1 h2
    simp only [dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> dsimp only at h1 h2 <;> omega
  · rw [P.ob_iff] at hx
    omega

/-! ## The bounds and the lookup -/

/-- The lookup's region is one of `segConsts`'. -/
theorem lk_mem : (addrOf spill1Label, 16) ∈ HashTable.poolRegions SegWalk.segConsts := by
  simp [HashTable.poolRegions, SegWalk.segConsts, addrOf, spill1Label]

/-- **The lookup**: its bytes, 16-aligned, not wrapping, apart from the frame and from the
callees' stack. -/
theorem Pre.lk_facts (P : r.Pre) :
    BytesAt r.m.dmem (addrOf spill1Label) lkBytes ∧ (addrOf spill1Label).toNat % 16 = 0 ∧
      NoWrap (addrOf spill1Label) 16 ∧ Apart (r.c.R - 8#64) 2808 (addrOf spill1Label) 16 ∧
      Apart (addrOf spill1Label) 16 (rspOf r.m - BitVec.ofNat 64 (r.c.S + 8)) (r.c.S + 8 + 8) := by
  obtain ⟨hpa, hca⟩ := P.on.segConsts
  obtain ⟨hb, hal⟩ := hpa (spill1Label, lkBytes) (by simp [SegWalk.segConsts, spill1Label, lkBytes])
  obtain ⟨⟨hnw, hst, -⟩, -⟩ := hca _ lk_mem
  exact ⟨hb, hal, hnw, (P.fr.segConsts _ lk_mem).symm, hst⟩

omit [Host] in
/-- An address `16`-aligned passes `alignFact`'s mask. -/
theorem mask_ok (x : BitVec 64) (hx : x.toNat % 16 = 0) :
    (BinOp.apply .and .W64 x (BitVec.ofNat 64 (16 - 1))).toNat < 1 := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  rw [show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hx]
  decide

/-- `R - 8 + o` is 16-aligned for `o ≡ 8`. -/
theorem Pre.align8 (P : r.Pre) {o : Nat} (ho : 8 ≤ o) (ho' : o < 2808) (h8 : o % 16 = 8) :
    (r.c.R - 8#64 + BitVec.ofInt 64 (o : Int)).toNat % 16 = 0 := by
  obtain ⟨hR, -, e8, hnw⟩ := P.nums
  have hR8 : 8 ≤ r.c.R.toNat := by omega
  have hal := P.pre.align
  rw [BitVec.ofInt_natCast, toNat_add_of_lt (by omega), e8]
  omega

/-- **The bounds of a cut.** -/
theorem Pre.bounds_ok (P : r.Pre) {env : Env} (hb : env.base 0 = r.c.R - 8#64)
    (hb1 : env.base 1 = addrOf spill1Label) : ∀ q ∈ bds, (q.1.eval env).toNat < q.2 := by
  have hlk := P.lk_facts.2.1
  intro q hq
  simp only [bds, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact mask_ok _ (by show (env.base 0 + BitVec.ofInt 64 ((72 : Nat) : Int)).toNat % 16 = 0
                        rw [hb]; exact P.align8 (by decide) (by decide) rfl)
  · exact mask_ok _ (by show (env.base 0 + BitVec.ofInt 64 ((152 : Nat) : Int)).toNat % 16 = 0
                        rw [hb]; exact P.align8 (by decide) (by decide) rfl)
  · exact mask_ok _ (by show (env.base 0 + BitVec.ofInt 64 ((168 : Nat) : Int)).toNat % 16 = 0
                        rw [hb]; exact P.align8 (by decide) (by decide) rfl)
  · exact mask_ok _ (by show (env.base 0 + BitVec.ofInt 64 ((200 : Nat) : Int)).toNat % 16 = 0
                        rw [hb]; exact P.align8 (by decide) (by decide) rfl)
  · exact mask_ok _ (by show (env.base 1 + BitVec.ofInt 64 ((0 : Nat) : Int)).toNat % 16 = 0
                        rw [hb1, show BitVec.ofInt 64 ((0 : Nat) : Int) = 0#64 from rfl,
                          BitVec.add_zero]
                        exact hlk)

/-! ## The cuts' environments -/

/-- The regions of a cut over `rsF`. -/
theorem regions_f {B : Cut2} (hrs : B.rs = rsF) {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).regions = [(g 17, 2808), (g 62, 16)] := by
  simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hrs, rsF]

/-- The bases of the frame and the lookup. -/
theorem base_f {B : Cut2} (hrs : B.rs = rsF) {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).base 0 = g 17 ∧ (B.envAt k g d).base 1 = g 62 := by
  simp [Env.base, regions_f (k := k) hrs]

/-- **A cut's environment is well formed**, its frame mapped. -/
theorem Pre.wf (P : r.Pre) {B : Cut2} (hrs : B.rs = rsF) (hro : B.ro = [1]) {g : Nat → BitVec 64}
    (hg : r.Gh g) {d : MachineData} (hmF : Mapped d.dmem (r.c.R - 8#64) 2808)
    (hmL : Mapped d.dmem (addrOf spill1Label) 16) : (B.envAt k g d).WFRo := by
  have hreg := regions_f (k := k) hrs (g := g) (d := d)
  rw [hg.base, hg.lk] at hreg
  obtain ⟨-, -, hlnw, hFL, -⟩ := P.lk_facts
  refine Env.wf_of_ro (by rw [hreg]; exact ⟨⟨hmF, P.fr.noWrap⟩, ⟨hmL, hlnw⟩, trivial⟩) ?_
  intro r' r'' b b' n n' hr hne h1 h2
  rw [hreg] at h1 h2
  have hr1 : r' < 2 := (List.getElem?_eq_some_iff.mp h1).1
  have hr2 : r'' < 2 := (List.getElem?_eq_some_iff.mp h2).1
  have hro' : r' ∉ [1] := by rw [← hro]; exact hr
  interval_cases r' <;> interval_cases r'' <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at h1 h2 <;> obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
  all_goals first | exact absurd rfl hne | exact hFL | exact absurd (List.mem_singleton_self _) hro'

/-- The lookup's bytes are mapped. -/
theorem lk_mapped {d : DataMem} (hb : BytesAt d (addrOf spill1Label) lkBytes) :
    Mapped d (addrOf spill1Label) 16 :=
  fun i hi ↦ Option.isSome_iff_exists.2 ⟨_, hb i (by simpa [lkBytes] using hi)⟩

/-- The lookup's words, as `lkW` states them. -/
theorem lk_words {d : DataMem} (hb : BytesAt d (addrOf spill1Label) lkBytes) :
    ∀ o v, (o = 0 ∧ v = gSpillLo ∨ o = 8 ∧ v = gSpillHi) → ∀ i < 8,
      d.get? (addrOf spill1Label + BitVec.ofNat 64 (o + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 v) i) := by
  rintro o v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) i hi
  · rw [hb (0 + i) (by simp [lkBytes]; omega)]
    interval_cases i <;> rfl
  · rw [hb (8 + i) (by simp [lkBytes]; omega)]
    interval_cases i <;> rfl

/-- **Outer memory is apart from the cut's regions**: neither the frame nor the lookup is `Ob`. -/
theorem Pre.outer (P : r.Pre) {B : Cut2} (hrs : B.rs = rsF) {g : Nat → BitVec 64} (hg : r.Gh g)
    {r' : Nat} {b : BitVec 64} {n : Nat} (hb : (B.regions g)[r']? = some (b, n)) :
    ∀ i < n, ¬ r.Ob (b + BitVec.ofNat 64 i) := by
  have hreg : B.regions g = [(r.c.R - 8#64, 2808), (addrOf spill1Label, 16)] := by
    simp [Cut.regions, hrs, rsF, hg.base, hg.lk]
  rw [hreg] at hb
  have hr : r' < 2 := (List.getElem?_eq_some_iff.mp hb).1
  obtain ⟨-, -, -, hnwF⟩ := P.nums
  intro i hi ho
  interval_cases r' <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
  · exact P.ob_not_frame ho (inRange_off0 hi)
  · obtain ⟨-, -, hlnw, -, hst⟩ := P.lk_facts
    exact not_inRange_of_apart' hlnw (ProverX64V3Clmul.Execute.SegWalk.stack_noWrap P.on.rt.1) hst (inRange_off0 hi)
      (P.ob_scratch ho)

/-! ## The entry -/

theorem gE_fixed (r : IC) : Fixed r.m 8 r.gE where
  regs rr := by
    have : rr.idx < 18 := by cases rr <;> decide
    simp only [IC.gE, this, ↓reduceIte]
    exact fixedG_reg r.m 8 rr
  ret := by simp [IC.gE, fixedG]
  base := by simp [IC.gE, fixedG]

theorem Pre.gE_gh (P : r.Pre) : r.Gh r.gE where
  base := by
    show fixedG r.m 8 17 = _
    simp [fixedG, P.pre.rsp]
  lk := rfl
  k0 := by
    show fixedG r.m 8 Reg64.r13.idx = _
    rw [fixedG_reg]; exact P.pre.k0
  k1 := rfl
  k2 := by
    show fixedG r.m 8 Reg64.r14.idx = _
    rw [fixedG_reg]; exact P.pre.k2
  c := rfl
  code := rfl

/-- **The entry's state matches the cut `E`.** -/
theorem Pre.entry_match (P : r.Pre) : Match (E.envAt k r.gE r.m) E.S r.m := by
  have hg := P.gE_gh
  have hfx := gE_fixed r
  obtain ⟨b0, b1⟩ := base_f (k := k) (B := E) rfl (g := r.gE) (d := r.m)
  rw [hg.base] at b0
  rw [hg.lk] at b1
  have hlb := P.lk_facts.1
  obtain ⟨w0, w1, w2⟩ := P.pre.vcW
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ P.bounds_ok b0 b1 p hp)
  · simp only [E, Inv.mk, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf r.m = (E.envAt k _ r.m).base 0 + BitVec.ofInt 64 8
      rw [b0, P.pre.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · exact (hfx.regs .r12).symm
    · exact (hfx.regs .rbp).symm
    · exact (hfx.regs .r13).symm
    · exact (hfx.regs .r14).symm
    · exact (hfx.regs .r15).symm
  · change r.m.dmem.get? ((E.envAt k _ r.m).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (E.envAt k _ r.m)) i)
    simp only [E, Inv.mk, vcW, lkW, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW P.codeW)
        (by show (BitVec.ofNat 64 r.b).toNat = _; exact toNat_ofNat_of_wordAt P.codeW (by decide)) i hi
    · rw [b0]; exact known_of_wordAt (FrameAddress.frameW P.pre.k1) rfl i hi
    · rw [b0]; exact known_of_wordAt (FrameAddress.frameW w0) rfl i hi
    · rw [b0]; exact known_of_wordAt (FrameAddress.frameW w1) rfl i hi
    · rw [b0]; exact known_of_wordAt (FrameAddress.frameW w2) rfl i hi
    · rw [b1]; exact lk_words hlb 0 gSpillLo (.inl ⟨rfl, rfl⟩) i hi
    · rw [b1]; exact lk_words hlb 8 gSpillHi (.inr ⟨rfl, rfl⟩) i hi
  · simp only [E, Inv.mk, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact b1

/-- **The entry is at the cut `E`.** -/
theorem Pre.entry_at (P : r.Pre) :
    r.At k E (Q r.MemF fun _ ↦ True) r.gE ⟨r.m, Host.addrOf (k + 8641)⟩ where
  pc := rfl
  fixed := gE_fixed r
  wf := P.wf rfl rfl P.gE_gh P.fr.mapped (lk_mapped P.lk_facts.1)
  m := P.entry_match
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer _ _ _ hb _ := P.outer rfl P.gE_gh hb
  born r hr := by cases hr
  p := ⟨P.gE_gh, P.on.df.df, fun _ _ ↦ rfl, trivial⟩

/-! ## A leaf at a cut -/

/-- A ghost `σ` does not name is kept. -/
theorem gOf_keep {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : σ.lookup j = none) :
    gOf σ env j = env.vars j := by
  simp [gOf, sv, h, Sym.eval]

/-- **The ghosts across an edge** whose `σ` keeps `Gh`'s. -/
theorem gh_of {σ : List (Nat × Sym)} (hσ : ghKeys.all (fun j ↦ σ.lookup j == none) = true)
    {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hg : r.Gh g) :
    r.Gh (gOf σ (A.envAt k g d)) := by
  simp only [ghKeys, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at hσ
  obtain ⟨h13, h14, h17, h23, h40, h41, h42, h43, h62⟩ := hσ
  refine ⟨(gOf_keep h17).trans hg.base, (gOf_keep h62).trans hg.lk, (gOf_keep h13).trans hg.k0,
    (gOf_keep h23).trans hg.k1, (gOf_keep h14).trans hg.k2, ?_, (gOf_keep h43).trans hg.code⟩
  rw [← hg.c]
  show (⟨_, _, _⟩ : F192) = _
  rw [gOf_keep h40, gOf_keep h41, gOf_keep h42]
  rfl

/-- **A leaf at a cut**: the edge's check, `dirtyRs` covered, the cut's own facts `Q'`. -/
theorem Pre.next (P : r.Pre) {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : r.At k A Q g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 2 S lim = true)
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hBrs : B.rs = rsF) (hBb : B.bounds = bds) (hBal : B.aliases = [])
    (hσ : ghKeys.all (fun j ↦ σ.lookup j == none) = true)
    (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    r.At k B Q' (gOf σ (A.envAt k g st.data)) st' := by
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

/-- **A cut of the piece is within the run's bytes**: the frame, and the lookup, which the code only reads. -/
theorem cut_in (hR : ρ.Ok) (hI : HIn ρ r.c.toHCtx) {B : Cut2} (hrs : B.rs = rsF) (hro : 1 ∈ B.ro) {g : Nat → BitVec 64} (hg : r.Gh g) (d : DataMem) :
    B.In (ρ.Rd d) (ρ.Wr d) g := by
  intro j b n hb i hi
  have hb' : (B.envAt 0 g r.m).regions[j]? = some (b, n) := hb
  rw [regions_f hrs, hg.base, hg.lk] at hb'
  match j with
  | 0 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb'
    have := hR.stk d _ (hI.frame _ (ProverAsm.Runtime.inRange_at _ hi))
    exact ⟨this.1, fun _ ↦ this.2⟩
  | 1 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb'
    exact ⟨hI.pools _ _ ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ lk_mem), ProverAsm.Runtime.inRange_at _ hi⟩, fun h ↦ absurd hro h⟩
  | j + 2 => simp at hb'

/-- **The walks' writes**: within ranges of `dirtyRs`, they are `WrF`'s. -/
theorem mem_edge {A : Cut2} {g : Nat → BitVec 64} {st : MachineState} {d' : MachineData}
    (hg : r.Gh g) (hrs : A.rs = rsF) {S : SState} (hm : Match (A.envAt k g st.data) S d')
    (hwf : (A.envAt k g st.data).WFRo) {lim : List (Nat × Nat × Nat)}
    (hlim : writesWithin S lim = true) (hsub : ∀ q ∈ lim, q ∈ dirtyRs) :
    SameOutside st.data.dmem d'.dmem r.WrF := by
  refine (hm.sameOutside_within hwf hlim).mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
  have hq' := hsub q hq
  have hr0 : q.1 = 0 := by
    simp only [dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> rfl
  rw [hr0, regions_f (k := k) hrs, hg.base] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  exact ⟨q, hq', h1, h2⟩

omit [Host] in
/-- `writesWithin` of an edge's check. -/
theorem writes_of {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p S lim = true) : writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

end IC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv
