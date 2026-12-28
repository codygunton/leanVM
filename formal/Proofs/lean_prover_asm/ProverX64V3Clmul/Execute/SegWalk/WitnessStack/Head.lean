module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Walks
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Loop
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `WitnessStack` handler (x86-64), the values' loop: one iteration

One iteration of the loop `put(b + j, vs[j])` runs as a `put` piece (`PutKit`): its context `X` the
handler's at the head's machine `X.d.m0`, the cell `t = b + j` and the word `vs[j]`.

- `LoopAt`: the loop's state at the head (`24 j` in R13, the cell in RBX, the values' pointer at
  `24(%rsp)`, `24 len` at `144(%rsp)`, value `j` in memory, read-only, apart from the frame and the
  segment, none of the callees' outer memory);
- `loopEx`, `gHd`: the loop's ghosts (`50` to `52`), the head's (value `j`'s address, ghost 22);
- `head_at`: the head's machine is at the cut `head`; `head_ens`: to `ens`;
- `iter_run`: from the head, `put` done at `exit`; `exit_next`: to the next head or the hint
  loop's next hint (250), the frame kept outside the iteration's writes (`IterOut`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessStack

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg toNat_ofNat_lt ult_ofNat)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF gE ExOk regions_eq base_rs AtP PN PX LPre
  KeptG keptGh lookup_none frIn_of trunc_eval stepped_keep cut_rsp allOf_mem)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)
open LeanVM.Parameters (E)

@[expose] public section

/-- The frame ranges an iteration's head writes: `32(%rsp)`, `48(%rsp)`, the value's copy at
`192(%rsp)`. -/
def fr : List (Nat × Nat) := [(32, 8), (48, 8), (192, 24)]

/-- **The loop's ghosts**: `24 j`, `24 len`, the values' pointer. -/
def loopEx (n : Nat) (ptr : BitVec 64) (j : Nat) : List (Nat × BitVec 64) :=
  [(50, BitVec.ofNat 64 (24 * j)), (51, BitVec.ofNat 64 (24 * n)), (52, ptr)]

/-- Value `j`'s address. -/
abbrev valA (ptr : BitVec 64) (j : Nat) : BitVec 64 := ptr + BitVec.ofNat 64 (24 * j)

/-- **The head's ghosts**: the kit's, value `j`'s address `a` as ghost 22. -/
def gHd [Kraken.Labels] (X : PCtx) (a : BitVec 64) (i : Nat) : BitVec 64 :=
  if i = 22 then a else gE X i

/-- **The loop at its head**, at the piece's entry `X.d.m0`: `24 j` in R13, the cell `t` in RBX,
the segment at `0(%rsp)`, the values' pointer at `24`, `24 len` at `144`; value `j` (the word
`X.v`) at `ptr + 24 j`, data memory that does not wrap, apart from the frame and the segment, none
of the callees' outer memory; `j < len`; the cell below `2^28`; the piece's own ghosts the loop's. -/
structure LoopAt [Kraken.Labels] (X : PCtx) (n : Nat) (ptr : BitVec 64) (j : Nat) : Prop where
  r13 : reg X.d.m0 .r13 = BitVec.ofNat 64 (24 * j)
  rbx : reg X.d.m0 .rbx = BitVec.ofNat 64 X.t
  segW : WordAt X.d.m0.dmem X.d.R 8 X.d.sa.toNat
  ptrW : WordAt X.d.m0.dmem (X.d.R + 24#64) 8 ptr.toNat
  lenW : WordAt X.d.m0.dmem (X.d.R + 144#64) 8 (24 * n)
  val : WordE X.d.m0.dmem (valA ptr j) X.v
  valMapped : Mapped X.d.m0.dmem (valA ptr j) 24
  valNw : NoWrap (valA ptr j) 24
  valFrame : Apart (valA ptr j) 24 (frameReg X.d.R).1 (frameReg X.d.R).2
  valSeg : Apart (valA ptr j) 24 X.d.sa segBytes
  valOut : ∀ i < 24, ¬ Out X.d (valA ptr j + BitVec.ofNat 64 i)
  df : X.d.m0.df = false
  jlt : j < n
  nLt : 24 * n < 2 ^ 64
  tlt : X.t < 2 ^ 28
  ex : X.ex = loopEx n ptr j

/-- At the head: the kit's facts on the entry's machine. -/
def PH [Kraken.Labels] (X : PCtx) : (Nat → BitVec 64) → MachineData → Prop :=
  PF X fr X.d.s fun _ ↦ True

/-- The frame bytes an iteration may change: a callee's return slot, `32(%rsp)`, `48(%rsp)`, the
value's copy at `192(%rsp)`. -/
def IterW (R : BitVec 64) (p : BitVec 64) : Prop :=
  InRange (R - 8#64) 8 p ∨ InRange (R + 32#64) 8 p ∨ InRange (R + 48#64) 8 p ∨
    InRange (R + 192#64) 24 p

/-- **After an iteration**, at `st`: RSP `R`, the direction flag clear, `put` done (a step from
the head), R15 kept, the frame kept outside `IterW`; at the head with `24 (j + 1)` in R13 and the
next cell in RBX while `j + 1 < n`, else at the hint loop's next hint. -/
def IterOut [Host] (Q : LoopCode) (k : Nat) (X : PCtx) (n j : Nat) (st : MachineState) : Prop :=
  rspOf st.data = X.d.R ∧ st.data.df = false ∧
    PutKit.Stepped X fr (X.d.s.put X.t X.v) (fun _ ↦ True) st.data ∧
    reg st.data .r15 = reg X.d.m0 .r15 ∧
    (∀ p, InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p → ¬ IterW X.d.R p →
      st.data.dmem.get? p = X.d.m0.dmem.get? p) ∧
    ((j + 1 < n ∧ st.pc = Host.addrOf (k + Q.i) ∧
        reg st.data .r13 = BitVec.ofNat 64 (24 * (j + 1)) ∧
        reg st.data .rbx = BitVec.ofNat 64 (X.t + 1)) ∨
      (j + 1 = n ∧ st.pc = Host.addrOf (k + 250)))

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx} {n : Nat} {ptr : BitVec 64} {j : Nat} (Q : LoopCode)

theorem LoopAt.exOk (L : LoopAt X n ptr j) : ExOk X := by
  intro p hp
  rw [L.ex] at hp ⊢
  simp only [loopEx, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact ⟨by simp, rfl⟩

theorem gHd_gh (H : HFrame X.d) (L : LoopAt X n ptr j) : Gh X (gHd X (valA ptr j)) :=
  (PutKit.gE_gh H L.exOk).of_eq (fun i hi ↦ by
    have : i ≠ 22 := by
      rcases hi with hi | hi
      · intro h; subst h; simp [keptGh] at hi
      · omega
    simp only [gHd, this, ↓reduceIte]) L.exOk

theorem gHd_fixed {a : BitVec 64} : Fixed X.d.m0 8 (gHd X a) where
  regs r := by
    have : r.idx ≠ 22 := by cases r <;> decide
    simp only [gHd, this, ↓reduceIte]
    exact PutKit.gE_fixed.regs r
  ret := PutKit.gE_fixed.ret
  base := PutKit.gE_fixed.base

/-- **The loop's ghosts** among the kit's. -/
theorem LoopAt.lgh (L : LoopAt X n ptr j) {g : Nat → BitVec 64} (hg : Gh X g) :
    g 50 = BitVec.ofNat 64 (24 * j) ∧ g 51 = BitVec.ofNat 64 (24 * n) ∧ g 52 = ptr := by
  have e : ∀ p ∈ loopEx n ptr j, g p.1 = p.2 := fun p hp ↦ hg.ex p (by rw [L.ex]; exact hp)
  exact ⟨e (50, _) List.mem_cons_self, e (51, _) (List.mem_cons_of_mem _ List.mem_cons_self),
    e (52, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

/-- The head's regions. -/
theorem head_regions (H : HFrame X.d) (L : LoopAt X n ptr j) {d : MachineData} :
    ((headAt Q.i).envAt k (gHd X (valA ptr j)) d).regions =
      [(X.d.R - 8#64, 2808), (X.d.sa, 272), (valA ptr j, 24)] := by
  exact (regions_eq (k := k) (B := headAt Q.i) (rest := [(22, 24)]) rfl (gHd_gh H L)).trans rfl

/-- **The head's state matches the cut `head`.** -/
theorem head_match (H : HFrame X.d) (L : LoopAt X n ptr j) :
    Match ((headAt Q.i).envAt k (gHd X (valA ptr j)) X.d.m0) (headAt Q.i).S X.d.m0 := by
  have hg := gHd_gh H L
  have hl := L.lgh hg
  have hS := H.on.held.full
  have hreg := head_regions Q (k := k) (d := X.d.m0) H L
  have b0 : ((headAt Q.i).envAt k (gHd X (valA ptr j)) X.d.m0).base 0 = X.d.R - 8#64 :=
    Env.base_eq (by rw [hreg]; rfl)
  have b1 : ((headAt Q.i).envAt k (gHd X (valA ptr j)) X.d.m0).base 1 = X.d.sa :=
    Env.base_eq (by rw [hreg]; rfl)
  have b2 : ((headAt Q.i).envAt k (gHd X (valA ptr j)) X.d.m0).base 2 = valA ptr j :=
    Env.base_eq (by rw [hreg]; rfl)
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w' hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
    (fun p hp ↦ ?_) (fun p hp ↦ by cases hp) (fun p hp ↦ ?_)
  · simp only [headAt, mkCut, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show rspOf X.d.m0 = ((headAt Q.i).envAt k _ X.d.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show X.d.m0.regs.get64 .r13 = gHd X (valA ptr j) 50
      rw [hl.1]; exact L.r13
    · show X.d.m0.regs.get64 .rbx = gHd X (valA ptr j) 33
      rw [hg.t]; exact L.rbx
    · exact ((gHd_fixed (a := valA ptr j)).regs .r15).symm
  · simp only [headAt, mkCut, frameWords, segWords, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    change X.d.m0.dmem.get? (((headAt Q.i).envAt k _ X.d.m0).base w'.r +
        BitVec.ofNat 64 (w'.off + i)) =
      some (Sym.byteOf (w'.v.eval ((headAt Q.i).envAt k _ X.d.m0)) i)
    rcases hw with ((rfl | rfl | rfl) | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact L.segW)) ?_ i hi
      show (((headAt Q.i).envAt k _ X.d.m0).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L.ptrW)
        (by show (gHd X (valA ptr j) 52).toNat = _; rw [hl.2.2]) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L.lenW)
        (by show (gHd X (valA ptr j) 51).toNat = _; rw [hl.2.1]; exact toNat_ofNat_lt L.nLt) i hi
    · rw [b2]
      exact known_of_wordAt (show WordAt _ (valA ptr j + BitVec.ofNat 64 0) 8 _ by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact L.val.1)
        (by show (gHd X (valA ptr j) 30).toNat = _; rw [hg.v0]; rfl) i hi
    · rw [b2]
      exact known_of_wordAt (show WordAt _ (valA ptr j + BitVec.ofNat 64 8) 8 _ from L.val.2.1)
        (by show (gHd X (valA ptr j) 31).toNat = _; rw [hg.v1]; rfl) i hi
    · rw [b2]
      exact known_of_wordAt (show WordAt _ (valA ptr j + BitVec.ofNat 64 16) 8 _ from L.val.2.2)
        (by show (gHd X (valA ptr j) 32).toNat = _; rw [hg.v2]; rfl) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.used
        (by show (gHd X (valA ptr j) 44).toNat = _; rw [hg.used]
            exact toNat_ofNat_of_wordAt hS.seg.used le_rfl) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.1
        (by show (gHd X (valA ptr j) 40).toNat = _; rw [hg.own0]
            exact toNat_ofNat_of_wordAt hS.seg.own.1 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.2.1
        (by show (gHd X (valA ptr j) 41).toNat = _; rw [hg.own1]
            exact toNat_ofNat_of_wordAt hS.seg.own.2.1 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.2.2.1
        (by show (gHd X (valA ptr j) 42).toNat = _; rw [hg.own2]
            exact toNat_ofNat_of_wordAt hS.seg.own.2.2.1 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.2.2.2
        (by show (gHd X (valA ptr j) 43).toNat = _; rw [hg.own3]
            exact toNat_ofNat_of_wordAt hS.seg.own.2.2.2 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.pages.1
        (by show (gHd X (valA ptr j) 45).toNat = _; rw [hg.pgt]) i hi
    · rw [b1]
      exact known_of_wordAt hS.pages.2
        (by show (gHd X (valA ptr j) 46).toNat = _; rw [hg.n]
            exact toNat_ofNat_of_wordAt hS.pages.2 le_rfl) i hi
  · simp only [headAt, mkCut, List.mem_singleton] at hp
    subst hp
    show (mkAdd64 (.var 52) (.var 50)).eval _ =
      ((headAt Q.i).envAt k (gHd X (valA ptr j)) X.d.m0).base 2 + BitVec.ofInt 64 0
    rw [eval_mkAdd64, b2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    show gHd X (valA ptr j) 52 + gHd X (valA ptr j) 50 = _
    rw [hl.1, hl.2.2]
  · exact PutKit.bounds_ok H.align b0 (os := [200]) (by decide) p hp

/-- **The head's machine is at the cut `head`.** -/
theorem head_at (H : HFrame X.d) (L : LoopAt X n ptr j) :
    At2 k X.d.m0 8 (Out X.d) NoH (headAt Q.i) (PH X) (gHd X (valA ptr j))
      ⟨X.d.m0, Host.addrOf (k + Q.i)⟩ where
  pc := rfl
  fixed := gHd_fixed
  wf := by
    have hreg := head_regions Q (k := k) (d := X.d.m0) H L
    have A01 : Apart (X.d.R - 8#64) 2808 X.d.sa 272 := H.frame.seg _ List.mem_cons_self
    have A02 : Apart (X.d.R - 8#64) 2808 (valA ptr j) 24 := L.valFrame.symm
    have A12 : Apart X.d.sa 272 (valA ptr j) 24 := L.valSeg.symm
    refine Env.wf_of_ro (by
        rw [hreg]
        exact ⟨⟨H.frame.mapped, H.frame.noWrap⟩, ⟨H.on.held.mapped _ List.mem_cons_self,
          H.on.held.disj.1 _ List.mem_cons_self⟩, ⟨L.valMapped, L.valNw⟩, trivial⟩) ?_
    intro r r' b b' m m' hr hne h1 h2
    rw [hreg] at h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr'3 : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hro : ((headAt Q.i).envAt k (gHd X (valA ptr j)) X.d.m0).roRegions = [2] := rfl
    rw [hro] at hr
    interval_cases r <;> simp at hr <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h1 <;>
      obtain ⟨rfl, rfl⟩ := h1 <;>
      interval_cases r' <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
    all_goals first
      | exact absurd rfl hne | exact A01 | exact A02 | exact A01.symm | exact A12
  m := head_match Q H L
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b m hr _ := by
    have hreg := head_regions Q (k := k) (d := X.d.m0) H L
    have hr' : ((headAt Q.i).envAt k (gHd X (valA ptr j)) X.d.m0).regions[r]? = some (b, m) := hr
    rw [hreg] at hr'
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases r <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame H
    · exact out_seg H
    · exact L.valOut
  born r hr := by cases hr
  p := ⟨gHd_gh H L, L.df, PutKit.stepped_refl H⟩

omit [Host] in
/-- **`ensure`'s new `used`**, the cell `t` below `2^32`: `max used (t + 1)`. -/
theorem usedT_eval [Kraken.Labels] {env : Env} {t u : Nat}
    (h33 : env.vars 33 = BitVec.ofNat 64 t) (h44 : env.vars 44 = BitVec.ofNat 64 u)
    (ht : t + 1 < 2 ^ 32) (hu : u < 2 ^ 64) : usedT.eval env = BitVec.ofNat 64 (max u (t + 1)) := by
  have htr := trunc_eval (e := .var 33) (env := env) h33 (by omega)
  have h1 : cell1T.eval env = BitVec.ofNat 64 (t + 1) := by
    show BinOp.apply .add .W64 ((Sym.un .trunc .W32 (.var 33)).eval env) (BitVec.ofNat 64 1) = _
    rw [htr]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [← BitVec.ofNat_add]
  have hc : t + 1 < 2 ^ 64 := by omega
  have eq64 : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (t + 1)) (BitVec.ofNat 64 u) =
      decide (t + 1 = u) := Arith.Put.eq64 hc hu
  show (if ((CmpOp.apply .ult .W64 (cell1T.eval env) (env.vars 44)) = false &&
      (CmpOp.apply .eq .W64 (cell1T.eval env) (env.vars 44)) = false) then cell1T.eval env
    else env.vars 44) = _
  rw [h1, h44, ult_ofNat hc hu, eq64]
  by_cases h1 : t + 1 < u
  · simp [h1, Nat.max_eq_left (Nat.le_of_lt h1)]
  · by_cases h2 : t + 1 = u
    · simp [h2]
    · simp [h1, h2, Nat.max_eq_right (by omega : u ≤ t + 1)]

/-- **An iteration's piece's facts**, the kit's (`LPre`). -/
theorem LoopAt.lpre (H : HFrame X.d) (L : LoopAt X n ptr j) : LPre X fr alOs where
  toHFrame := H
  ex := L.exOk
  tlt := L.tlt
  frIn := frIn_of H (by decide)
  osOk := by decide

/-- **From the head to `ens`**: `ensure(t)`, the value's lanes copied to `192(%rsp)`, `48(%rsp)`
and `32(%rsp)`. -/
theorem head_ens (hp : On ρ k X.d) (H : HFrame X.d) (L : LoopAt X n ptr j) (hv : Reads ρ (InRange (valA ptr j) 24))
    {g : Nat → BitVec 64} {st : MachineState} (h22 : g 22 = valA ptr j)
    (hA : At2 k X.d.m0 8 (Out X.d) NoH (headAt Q.i) (PH X) g st) :
    Eventually ρ.tr (AtP k X (ensAt Q.i) (PN X fr)) st := by
  obtain ⟨hg, -, -⟩ := hA.p
  have B := L.lpre H
  obtain ⟨cs, lv, hw, hlv⟩ := Q.hd
  refine hp.walk hA (On.roC hg h22 hp rfl (show 2 ∈ [2] by decide) hv _) hw (allOf_of_forall fun lf hlf ↦ by rw [(hlv lf hlf).1]; trivial)
    (allOf_of_forall fun lf hlf st' ⟨hm, _, hpc⟩ ↦ ?_)
  obtain ⟨hs, hok, hcov, hσE⟩ := hlv lf hlf
  rw [hs] at hpc
  have hu : X.d.s.seg.used < 2 ^ 64 := FrameAddress.wordAt_lt H.on.held.full.seg.used
  have hσ := lookup_none (σ := σHE lf.S) (ks := [47]) (by rw [hσE]; rfl) (by decide)
  have hg' : Gh X (gOf (σHE lf.S) ((headAt Q.i).envAt k g st.data)) := hg.over L.exOk hσ
  have h47 : gOf (σHE lf.S) ((headAt Q.i).envAt k g st.data) 47 =
      BitVec.ofNat 64 (max X.d.s.seg.used (X.t + 1)) := by
    show (sv (σHE lf.S) 47).eval _ = _
    rw [hσE]
    exact usedT_eval hg.t hg.used (by have := L.tlt; omega) hu
  exact .done _ (PutKit.ens_leaf B (A := headAt Q.i) (B := ensAt Q.i) (rest := [(22, 24)])
    (limF := limHF) rfl rfl ⟨rfl, rfl, rfl⟩ rfl (by simp [ensAt, mkCut, usedW]) hA (fun h ↦ h)
    hok hcov (by decide) hg' h47 hm hpc)

/-- **One iteration's `put`**: from the head, `put` done at `exit`, or a stop entry. -/
theorem iter_run (hp : On ρ k X.d) (hO : OverE ρ X.d.rt X.d.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (hSp : SpreadE ρ X.d.rt X.d.S) (H : HFrame X.d) (L : LoopAt X n ptr j)
    (hv : Reads ρ (InRange (valA ptr j) 24)) :
    Eventually ρ.tr (fun st ↦ AtP k X (exitAt Q.i) (PX X fr) st ∨ ρ.Stp st)
      ⟨X.d.m0, Host.addrOf (k + Q.i)⟩ :=
  (head_ens Q hp H L hv rfl (head_at Q H L)).bindR fun _ hN ↦
    PutKit.run_ens hp.ok hp.full hp.hin hp.code hO hG hSp (L.lpre H) (cutsAt_ok Q.i) Q.walks
      (fun env hg ↦ by
        show (env.vars 31).toNat % 256 ^ 8 = _
        rw [hg.v1]
        exact Nat.mod_eq_of_lt X.v.c1.lane.toBitVec.isLt)
      (fun env hg ↦ by
        show (env.vars 32).toNat % 256 ^ 8 = _
        rw [hg.v2]
        exact Nat.mod_eq_of_lt X.v.c2.lane.toBitVec.isLt)
      (fun h ↦ absurd h (by show ¬ false = true; decide)) hN

/-- The frame's bounds: `R` at least 8, the frame's 2800 bytes from it not wrapping. -/
theorem frame_num (H : HFrame X.d) : 8 ≤ X.d.R.toNat ∧ X.d.R.toNat + 2800 ≤ 2 ^ 64 := by
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hnw : NoWrap (X.d.R - 8#64) 2808 := H.frame.noWrap
  unfold NoWrap at hnw
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at hnw
  omega

/-- **From `exit`**: `24 (j + 1)` and the next cell, to the head or the hint loop's next hint
(`IterOut`). -/
theorem exit_next (hp : On ρ k X.d) (H : HFrame X.d) (L : LoopAt X n ptr j)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH (exitAt Q.i) (PX X fr) g st) :
    Eventually ρ.tr (IterOut Q k X n j) st := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hl := L.lgh hg
  have hreg := regions_eq (k := k) (B := exitAt Q.i) (rest := []) rfl hg (d := st.data)
  have hb0 : ((exitAt Q.i).envAt k g st.data).base 0 = X.d.R - 8#64 :=
    Env.base_eq (by rw [hreg]; rfl)
  have hN := frame_num H
  have e8 : (X.d.R - 8#64).toNat = X.d.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hj : j < n := L.jlt
  have hnL := L.nLt
  -- The frame at `exit`, outside the iteration's writes, as at the head.
  have hkeep : ∀ p, InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p → ¬ IterW X.d.R p →
      st.data.dmem.get? p = X.d.m0.dmem.get? p := by
    intro p hp hn
    have hpF : X.d.R.toNat - 8 ≤ p.toNat ∧ p.toNat < X.d.R.toNat - 8 + 2808 := by
      have := (ProverX64V3Clmul.Runtime.inRange_iff H.frame.noWrap).1 hp
      rw [show (frameReg X.d.R).1 = X.d.R - 8#64 from rfl, e8] at this
      exact this
    have hR : ∀ (o m : Nat), o + m ≤ 2800 → 0 < m → X.d.R.toNat + o ≤ p.toNat →
        p.toNat < X.d.R.toNat + o + m → InRange (X.d.R + BitVec.ofNat 64 o) m p :=
      fun o m h1 h2 h3 h4 ↦ by
        have e : (X.d.R + BitVec.ofNat 64 o).toNat = X.d.R.toNat + o :=
          ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]
        exact ⟨h3, h4⟩
    refine hA.frame p fun h ↦ ?_
    rcases h with ⟨q, hq, b, sz, hb, hq1, hq2⟩ | h | h | h
    · rw [hreg] at hb
      simp only [exitAt, mkCut, dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;>
        dsimp only at hq1 hq2 <;> (try rw [e8] at hq1 hq2)
      · exact hn (.inl ((ProverX64V3Clmul.Runtime.inRange_iff
          (by rw [e8]; omega)).2 ⟨by rw [e8]; omega, by rw [e8]; omega⟩))
      · exact hn (.inr (.inl (hR 32 8 (by decide) (by decide) (by omega) (by omega))))
      · exact hn (.inr (.inr (.inl (hR 48 8 (by decide) (by decide) (by omega) (by omega)))))
      · exact hn (.inr (.inr (.inr (hR 192 24 (by decide) (by decide) (by omega) (by omega)))))
      · have hap : Apart (X.d.R - 8#64) 2808 X.d.sa 272 := H.frame.seg _ List.mem_cons_self
        unfold Apart at hap
        rw [e8] at hap
        omega
    · exact h
    · obtain ⟨i, hi, hpi⟩ := addr_of_range (b := X.d.R - 8#64) (n := 2808) (a := p)
        (by rw [e8]; omega) (by rw [e8]; omega)
      rw [hpi] at h
      exact FrameAddress.out_frame H i hi h
    · have hm : (X.d.m0.dmem.get? p).isSome := mapped_byte H.frame.mapped hp
      unfold Unm at h
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at hm
      cases hm
  have eC : xCond.eval
      ((exitAt Q.i).envAt k g st.data) = decide (n = j + 1) := by
    show CmpOp.apply .eq .W64 (g 51) (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 50)) = _
    rw [hl.2.1, hl.1]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [← BitVec.ofNat_add, Arith.Put.eq64 hnL (by omega)]
    simp only [decide_eq_decide]
    omega
  have leaf : ∀ (S : SState) (st' : MachineState), writesWithin S [] = true →
      S.reg .rsp = some (.ptr 0 8) → S.reg .r13 = some (.bin .add .W64 (.lit 24) (.var 50)) →
      S.reg .rbx = some (.bin .add .W32 (.var 33) (.lit 1)) → S.reg .r15 = some (.var 15) →
      Match ((exitAt Q.i).envAt k g st.data) S st'.data →
      rspOf st'.data = X.d.R ∧ st'.data.df = false ∧
        PutKit.Stepped X fr (X.d.s.put X.t X.v) (fun _ ↦ True) st'.data ∧
        reg st'.data .r15 = reg X.d.m0 .r15 ∧
        (∀ p, InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p → ¬ IterW X.d.R p →
          st'.data.dmem.get? p = X.d.m0.dmem.get? p) ∧
        reg st'.data .r13 = BitVec.ofNat 64 (24 * (j + 1)) ∧
        reg st'.data .rbx = BitVec.ofNat 64 (X.t + 1) := by
    intro S st' hnil hrsp hr13 hrbx hr15 hm
    have hsame : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p := fun p ↦
      hm.sameOutside_within hA.wf hnil p fun ⟨_, hq, _⟩ ↦ by cases hq
    refine ⟨?_, hm.df.trans hdf, stepped_keep H hst
      (cut_rsp (B := exitAt Q.i) (rest := []) rfl rfl hA hg) (hm.kept_ro hA.wf) hsame
      (ProverAsm.Model.Segments.SegMem.keeps_put X.d.s X.t X.v).1 fun _ h ↦ h, ?_,
      fun p hp hn ↦ (hsame p).trans (hkeep p hp hn), ?_, ?_⟩
    · show st'.data.regs.get64 .rsp = _
      rw [hm.regs .rsp _ hrsp]
      show ((exitAt Q.i).envAt k g st.data).base 0 + BitVec.ofInt 64 8 = X.d.R
      rw [hb0]
      exact BitVec.sub_add_cancel _ _
    · show st'.data.regs.get64 .r15 = _
      rw [hm.regs .r15 _ hr15]
      exact hA.fixed.regs .r15
    · show st'.data.regs.get64 .r13 = _
      rw [hm.regs .r13 _ hr13]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 50) = _
      rw [hl.1]
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rw [← BitVec.ofNat_add]
      congr 1
      omega
    · show st'.data.regs.get64 .rbx = _
      rw [hm.regs .rbx _ hrbx]
      show BinOp.apply .add .W32 (g 33) (BitVec.ofNat 64 1) = _
      rw [hg.t]
      have ht := L.tlt
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      omega
  obtain ⟨cs, lv, hw, hlv⟩ := Q.ex
  refine hp.walk hA (obs_cut hp hA.p) hw (allOf_of_forall fun lf hlf ↦ ?_)
    (allOf_of_forall fun lf hlf st' ⟨hm, hcd, hpc⟩ ↦ ?_)
  · rcases (hlv lf hlf).2.2.2.2.2 with ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs] <;> trivial
  obtain ⟨hnil, hrsp, hr13, hrbx, hr15, hcase⟩ := hlv lf hlf
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := leaf lf.S st' hnil hrsp hr13 hrbx hr15 hm
  rcases hcase with ⟨hs, hc⟩ | ⟨hs, hc⟩ <;> rw [hs] at hpc
  · have h : xCond.eval ((exitAt Q.i).envAt k g st.data) = true :=
      allOf_mem (P := fun p : SBool × Bool ↦ p.1.eval ((exitAt Q.i).envAt k g st.data) = p.2)
        hcd hc
    rw [eC] at h
    exact .done _ ⟨a1, a2, a3, a4, a5, .inr ⟨(of_decide_eq_true h).symm, hpc⟩⟩
  · have h : xCond.eval ((exitAt Q.i).envAt k g st.data) = false :=
      allOf_mem (P := fun p : SBool × Bool ↦ p.1.eval ((exitAt Q.i).envAt k g st.data) = p.2)
        hcd hc
    rw [eC] at h
    have hne : n ≠ j + 1 := of_decide_eq_false h
    exact .done _ ⟨a1, a2, a3, a4, a5, .inl ⟨by omega, hpc, a6, a7⟩⟩

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessStack
