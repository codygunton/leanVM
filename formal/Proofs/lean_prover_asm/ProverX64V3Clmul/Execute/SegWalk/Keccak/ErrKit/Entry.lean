module

public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Setup

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): a piece's entry cut from the frame's words

`CellsKit.entry_at` builds a piece's entry cut from the loop's locals (`HintLocals`). Inside
`KECCAK` some of them no longer hold (the rounds use `96(%rsp)`, the unplaced write keeps its count
at `64(%rsp)`), so `entry_at` here takes only the words the cut states (`entryWords`): `fp` at
`64`, the program at `128` or `88`, the pc at `136` or `12`, the word at `xo(%rsp)`, each when the
cut lists it; its registers RSP `R`,
the entry's own, or `ExecError::new`'s site arguments loaded before the cut (`CellsKit.siteRegs`:
RSI the program, EDX the pc).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame)
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (mkCut knownWords xWord fpS gE Gh PF gE_gh
  gE_fixed base_rs regions_rs wf_rs)

@[expose] public section

/-- **The words an entry cut may state**: `CellsKit.knownWords xo` (`fp`, the program at `128`,
the pc at `136`, the word at `xo(%rsp)`), the program at `88` and the pc at `12` (ghosts 31,
32). -/
def entryWords (xo : Nat) : List Write :=
  knownWords xo ++ [⟨0, 96, 8, .var 31⟩, ⟨0, 20, 4, .var 32⟩]

/-- **A register of an entry cut**: RSP `R`, the entry's own, or a site argument holding at the
entry (`CellsKit.siteRegs`: RSI the program, RDX the pc, a `u32`). -/
def RegOk [Kraken.Labels] (z : HCtx) (p : Reg64 × Sym) : Prop :=
  p = (.rsp, .ptr 0 8) ∨ p.2 = .var p.1.idx ∨
    (p = (.rsi, .var 31) ∧ reg z.m0 .rsi = BitVec.ofNat 64 z.prog) ∨
    (p = (.rdx, .un (.bytes 0 4) .W64 (.var 32)) ∧ reg z.m0 .rdx = BitVec.ofNat 64 z.pc ∧
      z.pc < 2 ^ 32)

end

public section

variable [Host] {k : Nat} {z : HCtx}

/-- **The entry's state matches a cut of `mkCut`** whose registers are RSP `R` or the entry's and
whose words are among the loop's locals and the word at `xo(%rsp)`, each holding at the entry. -/
theorem entry_match (H : HFrame z) {xo x : Nat} {ws : List Write}
    (hfp : ⟨0, 72, 8, fpS⟩ ∈ ws → WordAt z.m0.dmem (z.R + 64#64) 8 z.fp)
    (hprog : ⟨0, 136, 8, .var 31⟩ ∈ ws → WordAt z.m0.dmem (z.R + 128#64) 8 z.prog)
    (hpc : ⟨0, 144, 4, .var 32⟩ ∈ ws → WordAt z.m0.dmem (z.R + 136#64) 4 z.pc)
    (hx : xWord xo ∈ ws → WordAt z.m0.dmem (z.R + BitVec.ofNat 64 xo) 8 x)
    (hprog88 : ⟨0, 96, 8, .var 31⟩ ∈ ws → WordAt z.m0.dmem (z.R + 88#64) 8 z.prog)
    (hpc12 : ⟨0, 20, 4, .var 32⟩ ∈ ws → WordAt z.m0.dmem (z.R + 12#64) 4 z.pc)
    {dl : List (Nat × Nat × Nat)} {i ret : Nat} {regs : List (Reg64 × Sym)}
    (hregs : ∀ p ∈ regs, RegOk z p)
    (hws : ∀ w ∈ ws, w ∈ entryWords xo) :
    Match ((mkCut dl i regs ws ret).envAt k (gE z x) z.m0) (mkCut dl i regs ws ret).S z.m0 := by
  have hg := gE_gh H x
  have hfx := gE_fixed H x
  have b0 : ((mkCut dl i regs ws ret).envAt k (gE z x) z.m0).base 0 = z.R - 8#64 := by
    rw [base_rs (k := k) rfl]; exact hg.base
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw j hj ↦ ?_) (fun p hp ↦ by simp [mkCut] at hp)
    (fun p hp ↦ by simp [mkCut] at hp) (fun p hp ↦ by simp [mkCut] at hp)
    (fun p hp ↦ by simp [mkCut] at hp)
  · obtain ⟨r, s⟩ := p
    have hp' : (r, s) ∈ regs ∨ (r = .r15 ∧ s = .var 15) := by
      simpa [mkCut, List.mem_append] using hp
    rcases hp' with hp' | ⟨rfl, rfl⟩
    · rcases hregs _ hp' with h | h | ⟨h, hv⟩ | ⟨h, hv, hlt⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        show rspOf z.m0 = ((mkCut dl i regs ws ret).envAt k (gE z x) z.m0).base 0 +
          BitVec.ofInt 64 8
        rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
      · dsimp only at h
        subst h
        exact (hfx.regs r).symm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact hv.trans hg.prog.symm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        show reg z.m0 .rdx = UnOp.apply (.bytes 0 4) .W64 (gE z x 32)
        rw [hv, hg.pc]
        simp only [UnOp.apply]
        have hl : (BitVec.ofNat 64 z.pc).toNat < 2 ^ 32 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          exact hlt
        exact (Sym.bytesOf_eq_of_lt hl).symm
    · exact (hfx.regs .r15).symm
  · have hw0 : w ∈ ws := by simpa [mkCut] using hw
    have hw' := hws w hw0
    simp only [entryWords, knownWords, CellsKit.frameWords, xWord, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw'
    change z.m0.dmem.get? (((mkCut dl i regs ws ret).envAt k (gE z x) z.m0).base w.r +
        BitVec.ofNat 64 (w.off + j)) =
      some (Sym.byteOf (w.v.eval ((mkCut dl i regs ws ret).envAt k (gE z x) z.m0)) j)
    rcases hw' with ((rfl | rfl | rfl) | rfl) | rfl | rfl <;> dsimp only at hj ⊢ <;> rw [b0]
    · have h := hfp hw0
      exact known_of_wordAt (FrameAddress.frameW h)
        (by show (gE z x 30).toNat = _; rw [hg.fp]; exact toNat_ofNat_of_wordAt h le_rfl) j hj
    · have h := hprog hw0
      exact known_of_wordAt (FrameAddress.frameW h)
        (by show (gE z x 31).toNat = _; rw [hg.prog]; exact toNat_ofNat_of_wordAt h le_rfl) j hj
    · have h := hpc hw0
      exact known_of_wordAt (FrameAddress.frameW h)
        (by show (gE z x 32).toNat = _; rw [hg.pc]; exact toNat_ofNat_of_wordAt h (by decide))
        j hj
    · have h := hx hw0
      exact known_of_wordAt (FrameAddress.frameW h)
        (by show (gE z x 33).toNat = _; rw [hg.hi]; exact toNat_ofNat_of_wordAt h le_rfl) j hj
    · have h := hprog88 hw0
      exact known_of_wordAt (FrameAddress.frameW h)
        (by show (gE z x 31).toNat = _; rw [hg.prog]; exact toNat_ofNat_of_wordAt h le_rfl) j hj
    · have h := hpc12 hw0
      exact known_of_wordAt (FrameAddress.frameW h)
        (by show (gE z x 32).toNat = _; rw [hg.pc]; exact toNat_ofNat_of_wordAt h (by decide))
        j hj

/-- **The entry is at a cut of `mkCut`** (`entry_match`'s), with `PF`. -/
theorem entry_at (H : HFrame z) {xo x : Nat} {ws : List Write}
    (hfp : ⟨0, 72, 8, fpS⟩ ∈ ws → WordAt z.m0.dmem (z.R + 64#64) 8 z.fp)
    (hprog : ⟨0, 136, 8, .var 31⟩ ∈ ws → WordAt z.m0.dmem (z.R + 128#64) 8 z.prog)
    (hpc : ⟨0, 144, 4, .var 32⟩ ∈ ws → WordAt z.m0.dmem (z.R + 136#64) 4 z.pc)
    (hx : xWord xo ∈ ws → WordAt z.m0.dmem (z.R + BitVec.ofNat 64 xo) 8 x)
    (hprog88 : ⟨0, 96, 8, .var 31⟩ ∈ ws → WordAt z.m0.dmem (z.R + 88#64) 8 z.prog)
    (hpc12 : ⟨0, 20, 4, .var 32⟩ ∈ ws → WordAt z.m0.dmem (z.R + 12#64) 4 z.pc)
    {dl : List (Nat × Nat × Nat)} {i ret : Nat} {regs : List (Reg64 × Sym)}
    (hregs : ∀ p ∈ regs, RegOk z p)
    (hws : ∀ w ∈ ws, w ∈ entryWords xo) (cw : List (Nat × Nat)) :
    At2 k z.m0 8 (Out z) NoH (mkCut dl i regs ws ret) (PF z x cw) (gE z x)
      ⟨z.m0, Host.addrOf (k + i)⟩ where
  pc := rfl
  fixed := gE_fixed H x
  wf := wf_rs H rfl (gE_gh H x) H.frame.mapped
  m := entry_match H hfp hprog hpc hx hprog88 hpc12 hregs hws
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := regions_rs (k := k) (B := mkCut dl i regs ws ret) rfl (g := gE z x) (d := z.m0)
    rw [(gE_gh H x).base] at hreg
    have hr' : ((mkCut dl i regs ws ret).envAt k (gE z x) z.m0).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr1 : r < 1 := (List.getElem?_eq_some_iff.mp hr').1
    obtain rfl : r = 0 := by omega
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    exact out_frame H
  born r hr := by cases hr
  p := ⟨gE_gh H x, H.on.df.df, fun _ _ ↦ rfl⟩

end

#guard_axioms entry_at

end ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit
