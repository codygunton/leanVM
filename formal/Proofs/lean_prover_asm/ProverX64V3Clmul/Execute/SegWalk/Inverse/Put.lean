module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.Inverse.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Inverse.Contract
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Loop
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Err
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Inverse` handler (x86-64): the put

The put runs as a `put` piece (`PutKit`): its context `X` the handler's at the put's entry
`X.d.m0` (2147, `.LBB520_368`), the cell `p` in RBX and the word `t` (`invOr0 w`) in R13, R8,
R14, at `48(%rsp)` and `192(%rsp)`.

- `StartAt`: the put's entry's facts;
- `start_at`: the entry's machine is at the cut `start`;
- `start_ens`: `ensure(p)` to `ens`;
- `put_run`: from the entry, `put(p, t)` done at the next hint (250), or a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Inverse.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF PN PX AtP LPre gE ExOk regions_rs
  base_rs ens_leaf usedT_eval)

@[expose] public section

/-- The frame ranges the put writes: the handler's. -/
abbrev fr : List (Nat × Nat) := fwRs

/-- **The put's entry**, at `X.d.m0`: RBX the cell `p`, R13, R8, R14 the word's lanes, at
`48(%rsp)` (lanes 0, 1) and `192(%rsp)`; the segment at `0(%rsp)`; no own ghosts. -/
structure StartAt (X : PCtx) : Prop where
  rbx : reg X.d.m0 .rbx = BitVec.ofNat 64 X.t
  r13 : reg X.d.m0 .r13 = X.v.c0.lane.toBitVec
  r8 : reg X.d.m0 .r8 = X.v.c1.lane.toBitVec
  r14 : reg X.d.m0 .r14 = X.v.c2.lane.toBitVec
  segW : WordAt X.d.m0.dmem X.d.R 8 X.d.sa.toNat
  w48 : WordAt X.d.m0.dmem (X.d.R + BitVec.ofNat 64 48) 8 X.v.c0.lane.toNat
  w56 : WordAt X.d.m0.dmem (X.d.R + BitVec.ofNat 64 56) 8 X.v.c1.lane.toNat
  w192 : WordAt X.d.m0.dmem (X.d.R + BitVec.ofNat 64 192) 8 X.v.c0.lane.toNat
  w200 : WordAt X.d.m0.dmem (X.d.R + BitVec.ofNat 64 200) 8 X.v.c1.lane.toNat
  w208 : WordAt X.d.m0.dmem (X.d.R + BitVec.ofNat 64 208) 8 X.v.c2.lane.toNat
  df : X.d.m0.df = false
  ex : X.ex = []

/-- At the entry: the kit's facts on the entry's machine. -/
def PS [Kraken.Labels] (X : PCtx) : (Nat → BitVec 64) → MachineData → Prop :=
  PF X fr X.d.s fun _ ↦ True

end

public section

theorem fr_ok : ∀ q ∈ fr, 0 < q.2 ∧ q.1 + q.2 ≤ 2800 := by decide +kernel

theorem alOs_ok : ∀ o ∈ alOs, 8 ≤ o ∧ (o - 8) % 16 = 0 := by decide

theorem nlim_in : PutKit.NlimIn cuts fr := by
  intro q hq
  simp only [cuts, nlim, List.mem_singleton] at hq
  subst hq
  exact ⟨rfl, by decide, by decide, by decide⟩

/-- The put's exit's dirty ranges are the handler's writes. -/
theorem exit_dirty : ObsKit.DirtyIn exit.dirty fwRs = true := by decide +kernel

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx}

omit [Host] in
theorem StartAt.exOk (S : StartAt X) : ExOk X := fun p hp ↦ by
  rw [S.ex] at hp; cases hp

/-- **The entry's state matches the cut `start`.** -/
theorem start_match (H : HFrame X.d) (S : StartAt X) :
    Match (start.envAt k (gE X) X.d.m0) start.S X.d.m0 := by
  have hg : Gh X (gE X) := PutKit.gE_gh H S.exOk
  have hS := H.on.held.full
  obtain ⟨b0, b1⟩ := base_rs (k := k) (B := start) (rest := []) rfl (g := gE X)
    (d := X.d.m0)
  rw [hg.base] at b0
  rw [hg.sa] at b1
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w' hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
    (fun p hp ↦ PutKit.bounds_ok H.align b0 alOs_ok p hp)
  · simp only [start, mkP, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf X.d.m0 = (start.envAt k _ X.d.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · exact S.rbx
    · exact S.r13
    · exact S.r8
    · exact S.r14
    · exact ((PutKit.gE_fixed (X := X)).regs .r15).symm
  · simp only [start, mkP, segW0, valWords, segWordsP, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    change X.d.m0.dmem.get? ((start.envAt k _ X.d.m0).base w'.r + BitVec.ofNat 64 (w'.off + i)) =
      some (Sym.byteOf (w'.v.eval (start.envAt k _ X.d.m0)) i)
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact S.segW)) ?_ i hi
      show ((start.envAt k _ X.d.m0).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [b0]; exact known_of_wordAt (FrameAddress.frameW S.w48) (by show (gE X 30).toNat = _; rw [hg.v0]; rfl) i hi
    · rw [b0]; exact known_of_wordAt (FrameAddress.frameW S.w56) (by show (gE X 31).toNat = _; rw [hg.v1]; rfl) i hi
    · rw [b0]; exact known_of_wordAt (FrameAddress.frameW S.w192) (by show (gE X 30).toNat = _; rw [hg.v0]; rfl) i hi
    · rw [b0]; exact known_of_wordAt (FrameAddress.frameW S.w200) (by show (gE X 31).toNat = _; rw [hg.v1]; rfl) i hi
    · rw [b0]; exact known_of_wordAt (FrameAddress.frameW S.w208) (by show (gE X 32).toNat = _; rw [hg.v2]; rfl) i hi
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

/-- **The entry's machine is at the cut `start`.** -/
theorem start_at (H : HFrame X.d) (S : StartAt X) :
    At2 k X.d.m0 8 (Out X.d) NoH start (PS X) (gE X) ⟨X.d.m0, Host.addrOf (k + 2147)⟩ where
  pc := rfl
  fixed := PutKit.gE_fixed
  wf := PutKit.wf_rs H rfl (PutKit.gE_gh H S.exOk) H.frame.mapped
    (H.on.held.mapped _ List.mem_cons_self)
  m := start_match H S
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := regions_rs (k := k) (B := start) (rest := []) rfl (g := gE X) (d := X.d.m0)
    have hg : Gh X (gE X) := PutKit.gE_gh H S.exOk
    rw [hg.base, hg.sa] at hreg
    have hr' : (start.envAt k (gE X) X.d.m0).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases r <;>
      simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame H
    · exact out_seg H
  born r hr := by cases hr
  p := ⟨PutKit.gE_gh H S.exOk, S.df, PutKit.stepped_refl H⟩

/-- **`ensure(p)`**: from the entry to `ens`, `used` stored. -/
theorem start_ens (hp : On ρ k X.d) (H : LPre X fr alOs) (S : StartAt X) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH start (PS X) g st) :
    Eventually ρ.tr (AtP k X ens (PN X fr)) st := by
  have hg : Gh X g := hA.p.1
  have hu : X.d.s.seg.used < 2 ^ 64 := FrameAddress.wordAt_lt H.on.held.full.seg.used
  have hc : X.t < 2 ^ 28 := H.tlt
  refine hp.walk hA (obs_cut hp hA.p) wS ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hσ : ∀ j, PutKit.KeptG j →
      ([(47, PutKit.usedT (.var 33))] : List (Nat × Sym)).lookup j = none :=
    PutKit.lookup_none (ks := [47]) rfl (by decide)
  have h47 : gOf [(47, PutKit.usedT (.var 33))] (start.envAt k g st.data) 47 =
      BitVec.ofNat 64 (max X.d.s.seg.used (X.t + 1)) :=
    usedT_eval hg.t hg.used (by omega) hu
  exact .done _ (ens_leaf H (A := start) (B := ens) (rest := []) (limF := []) rfl rfl
    ⟨rfl, rfl, rfl⟩ rfl (by simp [ens, mkP, usedW]) hA id ok_SE.1 ok_SE.2
    (fun q hq ↦ by cases hq) (hg.over S.exOk hσ) h47 hm hpc)

/-- **The put**: from its entry, `put(p, t)` done at the next hint (250), or a stop entry. -/
theorem put_run (hp : On ρ k X.d) (hO : OverE ρ X.d.rt X.d.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (hSp : SpreadE ρ X.d.rt X.d.S) (H : LPre X fr alOs) (S : StartAt X) :
    Eventually ρ.tr (fun st ↦ AtP k X exit (PX X fr) st ∨ ρ.Stp st)
      ⟨X.d.m0, Host.addrOf (k + 2147)⟩ :=
  (start_ens hp H S (start_at H.toHFrame S)).bindR fun _ hE ↦
    PutKit.run_ens hp.ok hp.full hp.hin hp.code hO hG hSp H cuts_ok walks PutKit.LaneSym.v1 PutKit.LaneSym.v2
      (fun h ↦ absurd h (by decide)) hE nlim_in

end

end ProverX64V3Clmul.Execute.SegWalk.Inverse.Put
