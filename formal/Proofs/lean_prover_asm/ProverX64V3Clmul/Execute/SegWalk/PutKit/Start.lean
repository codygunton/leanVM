module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Leaves
import Mathlib.Tactic.IntervalCases

/-!
# A `put` piece's start (x86-64)

A piece's context `X` is the handler's at the piece's first machine `X.d.m0`. Its start cut
(`StartShape`) states the frame and the segment, RSP `R`, registers each a ghost, R15 the entry's;
the segment's address at `0(%rsp)`, frame words each a ghost, the segment's `used`, own ranges and
page table (`startSeg`). `start_at`: the first machine is at the start cut, with the kit's facts
(`PF`) on the entry's machine, the ghosts `gE X`. `at_start`: a piece's entry machine at a cut over
the frame and the segment alone, given each of the cut's registers and words at the entry's ghosts.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PutKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg)

@[expose] public section

/-- The segment's words a start cut states: `used` (ghost 44), the own ranges (`224` to `236`,
ghosts 40 to 43), the page table's slice (`72`, `80`, ghosts 45, 46). -/
def startSeg : List Write :=
  [⟨1, 248, 8, .var 44⟩, ⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩,
    ⟨1, 236, 4, .var 43⟩, ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩]

/-- **A piece's start cut**: over the frame and the segment, RSP `R`, the registers `regs` (each a
ghost), R15 the entry's; the segment's address at `0(%rsp)`, the frame words `fws` (an offset from
`R`, a ghost; 8 bytes each), `startSeg`. -/
structure StartShape (A : Cut2) (regs : List (Reg64 × Nat)) (fws : List (Nat × Nat)) : Prop where
  rs : A.rs = rs
  regs : A.regs = (.rsp, .ptr 0 8) :: regs.map (fun p ↦ (p.1, Sym.var p.2)) ++ [(.r15, .var 15)]
  words : A.words =
    ⟨0, 8, 8, .ptr 1 0⟩ :: fws.map (fun p ↦ (⟨0, p.1 + 8, 8, .var p.2⟩ : Write)) ++ startSeg
  aliases : A.aliases = []
  labels : A.labels = []
  vregs : A.vregs = []
  bounds : A.bounds = []
  born : A.born = []

end

public section

variable [Host] {k : Nat} {X : PCtx} {A : Cut2} {regs : List (Reg64 × Nat)}
  {fws : List (Nat × Nat)}

/-- **The first machine's state matches a start cut**: its registers and frame words the ghosts'
values. -/
theorem start_match (H : HFrame X.d) (hex : ExOk X) (SS : StartShape A regs fws)
    (hr : ∀ p ∈ regs, reg X.d.m0 p.1 = gE X p.2)
    (hw : ∀ p ∈ fws, WordAt X.d.m0.dmem (X.d.R + BitVec.ofNat 64 p.1) 8 (gE X p.2).toNat)
    (hseg : WordAt X.d.m0.dmem X.d.R 8 X.d.sa.toNat) :
    Match (A.envAt k (gE X) X.d.m0) A.S X.d.m0 := by
  have hg : Gh X (gE X) := gE_gh H hex
  have hS := H.on.held.full
  obtain ⟨b0, b1⟩ := base_rs (k := k) (B := A) (rest := []) (by rw [SS.rs, List.append_nil])
    (g := gE X) (d := X.d.m0)
  rw [hg.base] at b0
  rw [hg.sa] at b1
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w' hw' i hi ↦ ?_)
    (fun p hp ↦ by rw [SS.labels] at hp; cases hp) (fun p hp ↦ by rw [SS.aliases] at hp; cases hp)
    (fun p hp ↦ by rw [SS.vregs] at hp; cases hp) (fun p hp ↦ by rw [SS.bounds] at hp; cases hp)
  · rw [SS.regs] at hp
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩ | rfl
    · show rspOf X.d.m0 = (A.envAt k _ X.d.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · exact hr q hq
    · exact ((gE_fixed (X := X)).regs .r15).symm
  · rw [SS.words] at hw'
    change X.d.m0.dmem.get? ((A.envAt k _ X.d.m0).base w'.r + BitVec.ofNat 64 (w'.off + i)) =
      some (Sym.byteOf (w'.v.eval (A.envAt k _ X.d.m0)) i)
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, startSeg,
      List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | ⟨q, hq, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hseg)) ?_ i hi
      show ((A.envAt k _ X.d.m0).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW (hw q hq)) rfl i hi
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

/-- **The first machine is at the start cut**, the kit's facts on the entry's machine. -/
theorem start_at (H : HFrame X.d) (hex : ExOk X) (SS : StartShape A regs fws)
    (hr : ∀ p ∈ regs, reg X.d.m0 p.1 = gE X p.2)
    (hw : ∀ p ∈ fws, WordAt X.d.m0.dmem (X.d.R + BitVec.ofNat 64 p.1) 8 (gE X p.2).toNat)
    (hseg : WordAt X.d.m0.dmem X.d.R 8 X.d.sa.toNat) (hdf : X.d.m0.df = false) {fr : List (Nat × Nat)} :
    At2 k X.d.m0 8 (Out X.d) NoH A (PF X fr X.d.s fun _ ↦ True) (gE X)
      ⟨X.d.m0, Host.addrOf (k + A.i)⟩ where
  pc := rfl
  fixed := gE_fixed
  wf := wf_rs H SS.rs (gE_gh H hex) H.frame.mapped (H.on.held.mapped _ List.mem_cons_self)
  m := start_match H hex SS hr hw hseg
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr' _ := by
    have hreg := regions_rs (k := k) (B := A) (rest := []) (by rw [SS.rs, List.append_nil])
      (g := gE X) (d := X.d.m0)
    have hg : Gh X (gE X) := gE_gh H hex
    rw [hg.base, hg.sa] at hreg
    have hr2 : (A.envAt k (gE X) X.d.m0).regions[r]? = some (b, n) := hr'
    rw [hreg] at hr2
    have hlt : r < 2 := (List.getElem?_eq_some_iff.mp hr2).1
    interval_cases r <;>
      simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr2 <;> obtain ⟨rfl, rfl⟩ := hr2
    · exact out_frame H
    · exact out_seg H
  born r hr' := by rw [SS.born] at hr'; cases hr'
  p := ⟨gE_gh H hex, hdf, stepped_refl H⟩

end

public section

variable [Host] {k : Nat} {X : PCtx}

/-- **A piece's entry at a cut** over the frame and the segment: its registers and words as the
entry's machine holds them (`hregs`, `hwords`). -/
theorem at_start (H : HFrame X.d) (hex : ExOk X) {fr : List (Nat × Nat)} {B : Cut2}
    (hrs : B.rs = rs) (hal : B.aliases = []) (hlab : B.labels = []) (hvr : B.vregs = [])
    (hborn : B.born = []) (hdf : X.d.m0.df = false) {os : List Nat} (hbd : B.bounds = aligned os)
    (hos : ∀ o ∈ os, 8 ≤ o ∧ (o - 8) % 16 = 0)
    (hregs : ∀ p ∈ B.regs, X.d.m0.regs.get64 p.1 = p.2.eval (B.envAt k (gE X) X.d.m0))
    (hwords : ∀ w ∈ B.words, WordAt X.d.m0.dmem
      ((B.envAt k (gE X) X.d.m0).base w.r + BitVec.ofNat 64 w.off) w.n
      (w.v.eval (B.envAt k (gE X) X.d.m0)).toNat) :
    At2 k X.d.m0 8 (Out X.d) NoH B (PF X fr X.d.s fun _ ↦ True) (gE X)
      ⟨X.d.m0, Host.addrOf (k + B.i)⟩ where
  pc := rfl
  fixed := gE_fixed
  wf := wf_rs H hrs (gE_gh H hex) H.frame.mapped (H.on.held.mapped _ List.mem_cons_self)
  m := by
    have hg : Gh X (gE X) := gE_gh H hex
    obtain ⟨b0, -⟩ := base_rs (k := k) (B := B) (rest := []) (by rw [hrs, List.append_nil])
      (g := gE X) (d := X.d.m0)
    rw [hg.base] at b0
    refine Cut2.match_of hregs (fun w hw i hi ↦ ?_) (fun p hp ↦ by rw [hlab] at hp; cases hp)
      (fun p hp ↦ by rw [hal] at hp; cases hp) (fun p hp ↦ by rw [hvr] at hp; cases hp)
      (fun p hp ↦ ?_)
    · exact known_of_wordAt (hwords w hw) rfl i hi
    · rw [hbd] at hp
      exact bounds_ok H.align b0 hos p hp
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := regions_rs (k := k) (B := B) (rest := []) (by rw [hrs, List.append_nil])
      (g := gE X) (d := X.d.m0)
    have hg : Gh X (gE X) := gE_gh H hex
    rw [hg.base, hg.sa] at hreg
    have hr' : (B.envAt k (gE X) X.d.m0).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases r <;>
      simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame H
    · exact out_seg H
  born r hr := by rw [hborn] at hr; cases hr
  p := ⟨gE_gh H hex, hdf, stepped_refl H⟩

end

end ProverX64V3Clmul.Execute.SegWalk.PutKit
