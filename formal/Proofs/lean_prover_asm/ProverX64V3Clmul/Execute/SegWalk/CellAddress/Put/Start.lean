module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Put.Copy
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `CellAddress` handler (x86-64), the put: its entry and `ensure(p)`

The put runs as a `put` piece (`PutKit`): its context `X` the handler's at the put's entry
`X.d.m0` (1453), the cell `p` in RBX and the word `g^c` (its first lane in R14, the others zero).

- `StartAt`: the put's entry's facts;
- `start_at`: the entry's machine is at the cut `start`;
- `start_ens`: `ensure(p)`, the word at `192(%rsp)`, to `ens`;
- `put_run`: from the entry, `put(p, g^c)` done at the next hint (250), or a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CellAddress.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF PN PX AtP LPre gE ExOk KeptG regions_rs
  base_rs ens_leaf usedT_eval)

@[expose] public section

/-- The frame range the put writes: the word at `192(%rsp)`. -/
def fr : List (Nat × Nat) := [(192, 24)]

/-- **The put's entry**, at `X.d.m0`: RBX the cell `p`, R14 the word's first lane, its other lanes
zero; the segment at `0(%rsp)`; no own ghosts. -/
structure StartAt (X : PCtx) : Prop where
  rbx : reg X.d.m0 .rbx = BitVec.ofNat 64 X.t
  r14 : reg X.d.m0 .r14 = X.v.c0.lane.toBitVec
  segW : WordAt X.d.m0.dmem X.d.R 8 X.d.sa.toNat
  df : X.d.m0.df = false
  ex : X.ex = []
  v1 : X.v.c1.lane.toNat = 0
  v2 : X.v.c2.lane.toNat = 0

/-- At the entry: the kit's facts on the entry's machine. -/
def PS [Kraken.Labels] (X : PCtx) : (Nat → BitVec 64) → MachineData → Prop :=
  PF X fr X.d.s fun _ ↦ True

end

public section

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
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
  · simp only [start, mkCut, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show rspOf X.d.m0 = (start.envAt k _ X.d.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show X.d.m0.regs.get64 .rbx = gE X 33
      exact S.rbx
    · show X.d.m0.regs.get64 .r14 = gE X 30
      exact S.r14
    · exact ((PutKit.gE_fixed (X := X)).regs .r15).symm
  · simp only [start, mkCut, frameWords, segWords, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    change X.d.m0.dmem.get? ((start.envAt k _ X.d.m0).base w'.r + BitVec.ofNat 64 (w'.off + i)) =
      some (Sym.byteOf (w'.v.eval (start.envAt k _ X.d.m0)) i)
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact S.segW)) ?_ i hi
      show ((start.envAt k _ X.d.m0).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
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
    At2 k X.d.m0 8 (Out X.d) NoH start (PS X) (gE X) ⟨X.d.m0, Host.addrOf (k + 1453)⟩ where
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

/-- **`ensure(p)`**: from the entry to `ens`, the word at `192(%rsp)`, `used` stored. -/
theorem start_ens (hp : On ρ k X.d) (H : LPre X fr []) (S : StartAt X) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH start (PS X) g st) :
    Eventually ρ.tr (AtP k X ens (PN X fr)) st := by
  have hg : Gh X g := hA.p.1
  have hu : X.d.s.seg.used < 2 ^ 64 := FrameAddress.wordAt_lt H.on.held.full.seg.used
  have hc : X.t < 2 ^ 28 := H.tlt
  refine hp.walk hA (obs_cut hp hA.p) wS ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have e : ∀ i, gOf (σE wS.S0) (start.envAt k g st.data) i =
      (sv [(31, .lit 0), (32, .lit 0), (47, PutKit.usedT (.var 33))] i).eval
        (start.envAt k g st.data) := fun i ↦ by rw [gOf, ok_E_vals]; rfl
  have h47 : gOf (σE wS.S0) (start.envAt k g st.data) 47 =
      BitVec.ofNat 64 (max X.d.s.seg.used (X.t + 1)) := by
    rw [e]; exact usedT_eval hg.t hg.used (by omega) hu
  have hg' : Gh X (gOf (σE wS.S0) (start.envAt k g st.data)) := by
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
  exact .done _ (ens_leaf H (A := start) (B := ens) (rest := []) (limF := [(0, 200, 224)]) rfl rfl
    ⟨rfl, rfl, rfl⟩ rfl (by simp [ens, mkCut, usedW]) hA id ok_SE.1 ok_SE.2 (by decide) hg' h47
    hm hpc)

/-- **The put**: from its entry, `put(p, g^c)` done at the next hint (250), or a stop entry. -/
theorem put_run (hp : On ρ k X.d) (hO : OverE ρ X.d.rt X.d.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (hSp : SpreadE ρ X.d.rt X.d.S) (H : LPre X fr []) (S : StartAt X) :
    Eventually ρ.tr (fun st ↦ AtP k X exit (PX X fr) st ∨ ρ.Stp st)
      ⟨X.d.m0, Host.addrOf (k + 1453)⟩ :=
  (start_ens hp H S (start_at H.toHFrame S)).bindR fun _ hE ↦
    PutKit.run_ens hp.ok hp.full hp.hin hp.code hO hG hSp H cuts_ok walks (PutKit.LaneSym.zero S.v1)
      (PutKit.LaneSym.zero S.v2) (fun _ ↦ ⟨S.v1, S.v2⟩) hE

end

end ProverX64V3Clmul.Execute.SegWalk.CellAddress.Put
