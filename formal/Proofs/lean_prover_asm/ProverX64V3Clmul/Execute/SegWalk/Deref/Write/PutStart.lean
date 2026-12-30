module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.PutCuts
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.RunL
import Mathlib.Tactic.IntervalCases
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Cert

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: `Pc`'s and `Fp`'s put, its entry

Each put copy (`Write.PutCuts`) runs as a `put` piece (`PutKit`): its context `X` the handler's at
the put's entry `X.d.m0`, the cell `a2`, the word `ofK g^k` (its first lane in R13, the others
zero), its own ghosts `a3` (`56`) and `a2`'s 8 bytes at `32(%rsp)` (`63`, `putEx`), the cell
their low 32 bits (`LowG`).

- `StartAt`: the put's entry's facts;
- `start_at`: the entry's machine is at the cut `putStart`;
- `start_ens`: `ensure(a2)`, the word at `192(%rsp)`, to `ens`;
- `put_runW`: from the entry, `put(a2, ofK g^k)` done at the bumps' entry (8317), or a stop
  entry; generic in the copy (its walks' facts given).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF PN PX AtP LPre gE ExOk KeptG regions_rs
  base_rs ens_leaf usedT_eval LowG WalksL Low33)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The frame range the put writes: the word at `192(%rsp)`. -/
def frP : List (Nat × Nat) := [(192, 24)]

/-- The copy's own ghosts: `a3` (`56`), `a2`'s 8 bytes (`63`). -/
def putEx (a3 v32 : Nat) : List (Nat × BitVec 64) :=
  [(56, BitVec.ofNat 64 a3), (63, BitVec.ofNat 64 v32)]

/-- **The put's entry**, at `X.d.m0`: R13 the word's first lane, its other lanes zero, RDI the
segment; the segment at `0(%rsp)`, `a2`'s 8 bytes at `32` (the cell their low 32 bits), `a3` at
`24` and `48`; the copy's own ghosts. -/
structure StartAt (X : PCtx) (a3 v32 : Nat) : Prop where
  r13 : reg X.d.m0 .r13 = X.v.c0.lane.toBitVec
  rdi : reg X.d.m0 .rdi = X.d.sa
  segW : WordAt X.d.m0.dmem X.d.R 8 X.d.sa.toNat
  a2W : WordAt X.d.m0.dmem (X.d.R + 32#64) 8 v32
  a3W : WordAt X.d.m0.dmem (X.d.R + 24#64) 8 a3
  a3W48 : WordAt X.d.m0.dmem (X.d.R + 48#64) 8 a3
  low : v32 % 2 ^ 32 = X.t
  df : X.d.m0.df = false
  ex : X.ex = putEx a3 v32
  v1 : X.v.c1.lane.toNat = 0
  v2 : X.v.c2.lane.toNat = 0

/-- The entry's further registers: none (`Pc`), or ESI `a2`'s 8 bytes (`Fp`). -/
def StartRegs (X : PCtx) (v32 : Nat) (regs : List (Reg64 × Sym)) : Prop :=
  regs = [] ∨ (regs = [(.rsi, .var 63)] ∧ reg X.d.m0 .rsi = BitVec.ofNat 64 v32)

/-- At the entry: the kit's facts on the entry's machine. -/
def PS [Kraken.Labels] (X : PCtx) : (Nat → BitVec 64) → MachineData → Prop :=
  PF X frP X.d.s fun _ ↦ True

end

public section

variable [Host] {E : RunCfg} {k : Nat} {X : PCtx} {a3 v32 : Nat}

omit [Host] in
theorem StartAt.exOk (S : StartAt X a3 v32) : ExOk X := fun p hp ↦ by
  rw [S.ex] at hp ⊢
  simp only [putEx, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact ⟨by simp, rfl⟩

omit [Host] in
theorem StartAt.g56 (S : StartAt X a3 v32) {g : Nat → BitVec 64} (hg : Gh X g) :
    g 56 = BitVec.ofNat 64 a3 :=
  hg.ex (56, BitVec.ofNat 64 a3) (by rw [S.ex]; simp [putEx])

omit [Host] in
theorem StartAt.g63 (S : StartAt X a3 v32) {g : Nat → BitVec 64} (hg : Gh X g) :
    g 63 = BitVec.ofNat 64 v32 :=
  hg.ex (63, BitVec.ofNat 64 v32) (by rw [S.ex]; simp [putEx])

/-- **The cell is the low 32 bits of ghost 63.** -/
theorem StartAt.lowG (S : StartAt X a3 v32) (ht : X.t < 2 ^ 32) : LowG X 63 := fun g hg ↦ by
  rw [S.g63 hg]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), S.low, Nat.mod_eq_of_lt ht]

/-- **The entry's state matches the cut `putStart`.** -/
theorem start_match (H : HFrame X.d) (S : StartAt X a3 v32) {P : PutIx}
    {regs : List (Reg64 × Sym)} (hr : StartRegs X v32 regs) :
    Match ((putStart P regs).envAt k (gE X) X.d.m0) (putStart P regs).S X.d.m0 := by
  have hg : Gh X (gE X) := PutKit.gE_gh H S.exOk
  have hS := H.on.held.full
  obtain ⟨b0, b1⟩ := base_rs (k := k) (B := putStart P regs) (rest := []) rfl (g := gE X)
    (d := X.d.m0)
  rw [hg.base] at b0
  rw [hg.sa] at b1
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w' hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
  · have hp' : p = (.rsp, .ptr 0 8) ∨ p = (.r13, .var 30) ∨ p = (.rdi, .ptr 1 0) ∨ p ∈ regs ∨
        p = (.r15, .var 15) := by
      simpa only [putStart, mkPut, List.cons_append, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false, List.nil_append] using hp
    rcases hp' with rfl | rfl | rfl | hp | rfl
    · show rspOf X.d.m0 = ((putStart P regs).envAt k _ X.d.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show X.d.m0.regs.get64 .r13 = gE X 30
      exact S.r13
    · show X.d.m0.regs.get64 .rdi = ((putStart P regs).envAt k _ X.d.m0).base 1 + BitVec.ofInt 64 0
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact S.rdi
    · rcases hr with rfl | ⟨rfl, hrsi⟩
      · cases hp
      · rw [List.mem_singleton] at hp
        subst hp
        show X.d.m0.regs.get64 .rsi = gE X 63
        rw [S.g63 hg]
        exact hrsi
    · exact ((PutKit.gE_fixed (X := X)).regs .r15).symm
  · simp only [putStart, mkPut, putWords, putSeg, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    change X.d.m0.dmem.get? (((putStart P regs).envAt k _ X.d.m0).base w'.r +
      BitVec.ofNat 64 (w'.off + i)) = some (Sym.byteOf (w'.v.eval
        ((putStart P regs).envAt k _ X.d.m0)) i)
    rcases hw with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact S.segW)) ?_ i hi
      show (((putStart P regs).envAt k _ X.d.m0).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW S.a2W)
        (by show (gE X 63).toNat = _; rw [S.g63 hg]
            exact toNat_ofNat_of_wordAt S.a2W le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW S.a3W)
        (by show (gE X 56).toNat = _; rw [S.g56 hg]
            exact toNat_ofNat_of_wordAt S.a3W le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW S.a3W48)
        (by show (gE X 56).toNat = _; rw [S.g56 hg]
            exact toNat_ofNat_of_wordAt S.a3W48 le_rfl) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.used
        (by show (gE X 44).toNat = _; rw [hg.used]
            exact toNat_ofNat_of_wordAt hS.seg.used le_rfl) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.1
        (by show (gE X 40).toNat = _; rw [hg.own0]
            exact toNat_ofNat_of_wordAt hS.seg.own.1 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.2.1
        (by show (gE X 41).toNat = _; rw [hg.own1]
            exact toNat_ofNat_of_wordAt hS.seg.own.2.1 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.2.2.1
        (by show (gE X 42).toNat = _; rw [hg.own2]
            exact toNat_ofNat_of_wordAt hS.seg.own.2.2.1 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.2.2.2
        (by show (gE X 43).toNat = _; rw [hg.own3]
            exact toNat_ofNat_of_wordAt hS.seg.own.2.2.2 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.pages.1
        (by show (gE X 45).toNat = _; rw [hg.pgt]) i hi
    · rw [b1]
      exact known_of_wordAt hS.pages.2
        (by show (gE X 46).toNat = _; rw [hg.n]
            exact toNat_ofNat_of_wordAt hS.pages.2 le_rfl) i hi

/-- **The entry's machine is at the cut `putStart`.** -/
theorem start_at (H : HFrame X.d) (S : StartAt X a3 v32) {P : PutIx} {regs : List (Reg64 × Sym)}
    (hr : StartRegs X v32 regs) :
    At2 k X.d.m0 8 (Out X.d) NoH (putStart P regs) (PS X) (gE X)
      ⟨X.d.m0, Host.addrOf (k + P.start)⟩ where
  pc := rfl
  fixed := PutKit.gE_fixed
  wf := PutKit.wf_rs H rfl (PutKit.gE_gh H S.exOk) H.frame.mapped
    (H.on.held.mapped _ List.mem_cons_self)
  m := start_match H S hr
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr' _ := by
    have hreg := regions_rs (k := k) (B := putStart P regs) (rest := []) rfl (g := gE X)
      (d := X.d.m0)
    have hg : Gh X (gE X) := PutKit.gE_gh H S.exOk
    rw [hg.base, hg.sa] at hreg
    have hr'' : ((putStart P regs).envAt k (gE X) X.d.m0).regions[r]? = some (b, n) := hr'
    rw [hreg] at hr''
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp hr'').1
    interval_cases r <;>
      simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr'' <;> obtain ⟨rfl, rfl⟩ := hr''
    · exact out_frame H
    · exact out_seg H
  born r hr' := by cases hr'
  p := ⟨PutKit.gE_gh H S.exOk, S.df, PutKit.stepped_refl H⟩

omit [Host] in
/-- `ensure`'s `used` from `a2`'s 8 bytes: as from the cell. -/
theorem usedT_eq [Kraken.Labels] {env : Env} (hl : Low33 env 63) :
    (PutKit.usedT (.var 63)).eval env = (PutKit.usedT (.var 33)).eval env := by
  simp only [PutKit.usedT, PutKit.usedS, SBool.eval, Sym.eval, UnOp.apply, hl]
  rfl

/-- **`ensure(a2)`**: from the entry to `ens`, the word at `192(%rsp)`, `used` stored. -/
theorem start_ens (hR : E.Ok) (hI : HIn E X.d) (hp : Placed code k) (H : LPre X frP []) (S : StartAt X a3 v32) {P : PutIx}
    {regs : List (Reg64 × Sym)} {cs : List Nat} {S0 : SState}
    (hw : run code jt cs (putStart P regs).i (putStart P regs).S =
      some [{ conds := [], S := S0, stop := .at (putCuts P).ens.i }])
    (hok : edgeOk2 (σEP S0) (putStart P regs) (putCuts P).ens 2 S0
      ([(0, 200, 224)] ++ [(1, 248, 256)]) = true)
    (hcov : ((putStart P regs).dirty ++ ([(0, 200, 224)] ++ [(1, 248, 256)])).all
      (covered (σEP S0) [] (putStart P regs) (putCuts P).ens) = true)
    (hvals : σEP S0 = [(31, .lit 0), (32, .lit 0), (47, PutKit.usedT (.var 63))])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH (putStart P regs) (PS X) g st) :
    Eventually E.tr (AtP k X (putCuts P).ens (PN X frP)) st := by
  have hg : Gh X g := hA.p.1
  have hu : X.d.s.seg.used < 2 ^ 64 := FrameAddress.wordAt_lt H.on.held.full.seg.used
  have hc : X.t < 2 ^ 28 := H.tlt
  refine At2.walkE hR hp hA (PutKit.cut_rs hR hI rfl hg.base hg.sa _) hw ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have e : ∀ i, gOf (σEP S0) ((putStart P regs).envAt k g st.data) i =
      (sv [(31, .lit 0), (32, .lit 0), (47, PutKit.usedT (.var 63))] i).eval
        ((putStart P regs).envAt k g st.data) := fun i ↦ by rw [gOf, hvals]
  have hlo : Low33 ((putStart P regs).envAt k g st.data) 63 :=
    (S.lowG (by omega)).low33 H (env := (putStart P regs).envAt k g st.data) hg
  have h47 : gOf (σEP S0) ((putStart P regs).envAt k g st.data) 47 =
      BitVec.ofNat 64 (max X.d.s.seg.used (X.t + 1)) := by
    rw [e]
    exact (usedT_eq hlo).trans (usedT_eval hg.t hg.used (by omega) hu)
  have hg' : Gh X (gOf (σEP S0) ((putStart P regs).envAt k g st.data)) := by
    refine hg.of_eq (fun i hi ↦ ?_) S.exOk
    rw [e]
    by_cases h3 : i = 31 ∨ i = 32
    · rcases h3 with rfl | rfl
      · refine (BitVec.eq_of_toNat_eq ?_).trans hg.v1.symm
        rw [show X.v.c1.lane.toBitVec.toNat = X.v.c1.lane.toNat from rfl, S.v1]; rfl
      · refine (BitVec.eq_of_toNat_eq ?_).trans hg.v2.symm
        rw [show X.v.c2.lane.toBitVec.toNat = X.v.c2.lane.toNat from rfl, S.v2]; rfl
    · have h47' : i ≠ 47 := by
        rcases (show i ∈ PutKit.keptGh ∨ 50 ≤ i from hi) with hi | hi
        · intro h; subst h; simp [PutKit.keptGh] at hi
        · omega
      simp only [sv, List.lookup, beq_eq_false_iff_ne.2 (show i ≠ 31 by omega),
        beq_eq_false_iff_ne.2 (show i ≠ 32 by omega), beq_eq_false_iff_ne.2 h47',
        Option.getD_none]
      rfl
  exact .done _ (ens_leaf H (A := putStart P regs) (B := (putCuts P).ens) (limF := [(0, 200, 224)])
    rfl rfl ⟨rfl, rfl, rfl⟩ rfl (by simp [putCuts, mkPut]) hA id hok hcov (by decide) hg' h47
    hm hpc)

/-- **A put copy**: from its entry, `put(t, v)` done at the bumps' entry (8317), or a stop
entry. -/
theorem put_runW (hR : E.Ok) (hF : E.Full) (hI : HIn E X.d) (hp : Placed code k) (hO : OverE E X.d.rt X.d.S)
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (hSp : SpreadE E X.d.rt X.d.S) (H : LPre X frP []) (S : StartAt X a3 v32)
    {P : PutIx} {regs : List (Reg64 × Sym)} (hr : StartRegs X v32 regs) {cs : List Nat}
    {S0 : SState}
    (hw : run code jt cs (putStart P regs).i (putStart P regs).S =
      some [{ conds := [], S := S0, stop := .at (putCuts P).ens.i }])
    (hok : edgeOk2 (σEP S0) (putStart P regs) (putCuts P).ens 2 S0
      ([(0, 200, 224)] ++ [(1, 248, 256)]) = true)
    (hcov : ((putStart P regs).dirty ++ ([(0, 200, 224)] ++ [(1, 248, 256)])).all
      (covered (σEP S0) [] (putStart P regs) (putCuts P).ens) = true)
    (hvals : σEP S0 = [(31, .lit 0), (32, .lit 0), (47, PutKit.usedT (.var 63))])
    (hC : (putCuts P).Ok []) (W : WalksL (putCuts P) jt 63 (.reg .rdx) (.reg .rcx) (.reg .rax)) :
    Eventually E.tr (fun st ↦ AtP k X (putCuts P).exit (PX X frP) st ∨ E.Stp st)
      ⟨X.d.m0, Host.addrOf (k + P.start)⟩ :=
  (start_ens hR hI hp H S hw hok hcov hvals (start_at H.toHFrame S hr)).bindR fun _ hE ↦
    PutKit.run_ensL hR hF hI hp hO hG hSp H (S.lowG (by have := H.tlt; omega)) hC W S.v1 S.v2 hE
      ⟨rfl, rfl, rfl⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
