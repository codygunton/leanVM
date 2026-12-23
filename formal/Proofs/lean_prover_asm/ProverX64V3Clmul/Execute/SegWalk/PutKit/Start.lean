module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Glue
import Mathlib.Tactic.IntervalCases

/-!
# A piece's entry at a cut over the frame and the segment (x86-64)

`at_start`: a piece's entry machine `X.d.m0` is at a cut `B` over the frame and the segment alone
(no aliases, labels, vector registers or born regions; its bounds the aligned frame words `os`),
the direction flag clear, given each of `B`'s registers and words at the entry's ghosts `gE X`, as values. A piece that
starts after another's end re-bases there (`HCtx.at`) and proves its first cut's state from the
machine's, not from the previous cut's symbols.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PutKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt out_frame out_seg)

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
