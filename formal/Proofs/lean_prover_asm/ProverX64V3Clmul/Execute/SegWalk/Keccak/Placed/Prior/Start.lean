module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Start
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Writes
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the prior words: a piece's start with a block

`at_startR`: a `PutKit` piece's entry machine at a cut over the frame, the segment and one more
region (a temporary block, here the cells' block or a prior slot), given the region's facts
and the cut's registers and words at the entry. `PutKit.at_start` with the third region.

`XP`: a piece over the placed write's state `PAt` at its machine (`zAt`), and the facts a block of
`T` gives such a cut (`block_facts`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt out_frame out_seg
  not_out below_of_window)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF gE ExOk regions_rs gE_gh gE_fixed
  stepped_refl fs_ok)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open LeanVM LeanVM.Parameters LeanVM.Semantics

public section

variable [Host] {k : Nat} {X : PCtx}

/-- **A piece's entry machine at a cut with one more region** `(g j, n)`: data memory that does not
wrap, apart from the frame and the segment, none of it outer memory; the cut's registers and words
as the entry's machine holds them. -/
theorem at_startR (H : HFrame X.d) (hex : ExOk X) {fr : List (Nat × Nat)} {B : Cut2} {j n : Nat}
    (hrs : B.rs = PutKit.rs ++ [(j, n)]) (hal : B.aliases = []) (hlab : B.labels = [])
    (hvr : B.vregs = []) (hborn : B.born = [])
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gE X) X.d.m0)).toNat < q.2)
    (hdf : X.d.m0.df = false)
    (hmap : Mapped X.d.m0.dmem (gE X j) n) (hnw : NoWrap (gE X j) n)
    (hF : Apart (gE X j) n (X.d.R - 8#64) 2808) (hS : Apart (gE X j) n X.d.sa 272)
    (hout : ∀ i < n, ¬ Out X.d (gE X j + BitVec.ofNat 64 i))
    (hregs : ∀ p ∈ B.regs, X.d.m0.regs.get64 p.1 = p.2.eval (B.envAt k (gE X) X.d.m0))
    (hwords : ∀ w ∈ B.words, WordAt X.d.m0.dmem
      ((B.envAt k (gE X) X.d.m0).base w.r + BitVec.ofNat 64 w.off) w.n
      (w.v.eval (B.envAt k (gE X) X.d.m0)).toNat) :
    At2 k X.d.m0 8 (Out X.d) NoH B (PF X fr X.d.s fun _ ↦ True) (gE X)
      ⟨X.d.m0, Host.addrOf (k + B.i)⟩ := by
  have hg : Gh X (gE X) := gE_gh H hex
  have hreg := regions_rs (k := k) (B := B) (rest := [(j, n)]) hrs (g := gE X) (d := X.d.m0)
  rw [hg.base, hg.sa] at hreg
  simp only [List.map_cons, List.map_nil] at hreg
  exact {
    pc := rfl
    fixed := gE_fixed
    wf := by
      obtain ⟨hFm, hSm, A01⟩ := fs_ok H H.frame.mapped (H.on.held.mapped _ List.mem_cons_self)
      refine Env.wf_of_ro (by rw [hreg]; exact ⟨hFm, hSm, ⟨hmap, hnw⟩, trivial⟩) ?_
      intro r r' b b' m m' _ hne h1 h2
      rw [hreg] at h1 h2
      have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
      have hr'3 : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
      interval_cases r <;> interval_cases r' <;>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at h1 h2 <;> obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
      all_goals first
        | exact absurd rfl hne | exact A01 | exact Or.symm A01 | exact hF | exact Or.symm hF
        | exact hS | exact Or.symm hS
    m := by
      refine Cut2.match_of hregs (fun w hw i hi ↦ ?_) (fun p hp ↦ by rw [hlab] at hp; cases hp)
        (fun p hp ↦ by rw [hal] at hp; cases hp) (fun p hp ↦ by rw [hvr] at hp; cases hp)
        hbd
      exact known_of_wordAt (hwords w hw) rfl i hi
    kept := fun _ h ↦ h
    frame := fun _ _ ↦ rfl
    outer := fun r b m hr _ ↦ by
      have hr' : (B.envAt k (gE X) X.d.m0).regions[r]? = some (b, m) := hr
      rw [hreg] at hr'
      have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp hr').1
      interval_cases r <;>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
      · exact out_frame H
      · exact out_seg H
      · exact hout
    born := fun r hr ↦ by rw [hborn] at hr; cases hr
    p := ⟨hg, hdf, stepped_refl H⟩ }

end

/-! ## A piece over the placed write's state -/

@[expose] public section

/-- **The piece at the state's machine** `m`: the handler's context with the runtime `σ1`, the
tables `h1`, the machine `s`, `TABLE` `tb1` and the entry `m` (`zAt`), the cell `t`, its own
ghosts `ex`. -/
def XP [Kraken.Labels] (c : OpCtx) (σ1 : RtState) (h1 : SegHdrs) (s : SegMem GPow)
    (tb1 : Option GPowHdr) (m : MachineData) (t : Nat) (ex : List (Nat × BitVec 64)) : PCtx :=
  ⟨zAt c σ1 h1 s tb1 m, t, ProverAsm.Model.Execute.wordOf 0, ex⟩

end

public section

variable [Host] {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {T : List Region} {σ1 : RtState} {h1 : SegHdrs} {s : SegMem GPow}
  {tb1 : Option GPowHdr} {m : MachineData}

/-- **A sub-range of a temporary block** at the state's machine: data memory that does not wrap,
apart from the frame and the segment, none of it the piece's outer memory. -/
theorem block_facts (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {t : Nat}
    {ex : List (Nat × BitVec 64)} {b : Region} (hb : b ∈ T) {o n : Nat} (hon : o + n ≤ b.2)
    (hn : 0 < n) :
    Mapped m.dmem (b.1 + BitVec.ofNat 64 o) n ∧ NoWrap (b.1 + BitVec.ofNat 64 o) n ∧
      Apart (b.1 + BitVec.ofNat 64 o) n (c.R - 8#64) 2808 ∧
      Apart (b.1 + BitVec.ofNat 64 o) n c.sa 272 ∧
      ∀ i < n, ¬ Out (XP c σ1 h1 s tb1 m t ex).d (b.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hbL : b ∈ (la, 24) :: hk'.block lanesBytes ++ T := List.mem_append_right _ hb
  obtain ⟨hm, hnw, -⟩ := M.mapped b hbL
  have HF := M.hframe
  have hout : ∀ i < b.2, ¬ Out (XP c σ1 h1 s tb1 m t ex).d (b.1 + BitVec.ofNat 64 i) :=
    not_out HF hnw (fun i hi ho ↦ M.off.notOwned _ ⟨b, hbL, inRange_off0 hi⟩ ho)
      (by
        have := M.off.stack b hbL
        show Apart b.1 b.2 (c.R - 8#64 - BitVec.ofNat 64 c.S) c.S
        unfold Apart at this ⊢
        omega)
      (fun r hr ↦ M.off.seg b hbL r (by
        rcases List.mem_append.1 hr with h | h <;> simp [segRegions, h]))
      (fun q hq ↦ by rw [List.mem_singleton.1 hq]; exact M.off.table b hbL)
  refine ⟨fun i hi ↦ ?_, FrameAddress.nw_sub hnw hon hn,
    FrameAddress.apart_sub' hnw hon hn (M.off.frame b hbL),
    FrameAddress.apart_sub' hnw hon hn (M.off.seg b hbL _ List.mem_cons_self),
    FrameAddress.not_out_sub hon hout⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hm _ (by omega)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior
