module

public import ProverAsm.Layout.X64.Build.Back.EndModel
public import ProverAsm.Layout.X64.Build.S3.PadRun
public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Walks
public import ProverAsm.Layout.Jobs.WordsEff
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Heavy
public import ProverAsm.Runtime.RegsIn
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.WalkIn
public import ProverAsm.Contract.Layout.BuildCallees
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Witness.X64.Tramp.Stream

/-!
# A fill of the model's buffers in memory

- `BufMem.fill`: the model's buffers in memory across a fill of the model's, whose bytes `Wr` hold no slot written
  before.
- `win_col`: the first five windows are pieces of the stack.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Jobs

set_option Elab.async false

@[expose] public section

/-- Window `c`'s first slot in memory, the stack at `ba.q`. -/
def colOf (ba : BufAddrs) (wins : Array Win) (c : Nat) : BitVec 64 :=
    ba.q + BitVec.ofNat 64 (8 * (wins.getD c Win.empty).off)

/-- Window `c`'s length. -/
def lenOf (wins : Array Win) (c : Nat) : Nat := (wins.getD c Win.empty).len

end

public section

section
variable [Kraken.Labels] {σ0 σ σ' : RtState} {m0 d d' : MachineData} {a : BuildArgs} {g g' : Nat → BitVec 64}
    {ba : BufAddrs} {b b1 b2 : Bufs}
  {wins W : Array Win} {n κ : Nat}

/-- **The buffers across a fill.** -/
theorem _root_.ProverAsm.Layout.X64.Build.BufMem.fill (hb : BufMem σ0 m0 a g ba b1 W σ d)
    (hst : Bufs.Stage (slotK d'.dmem ba) b1 b2)
    {Wr : BitVec 64 → Prop}
    (hWr : ∀ q, Wr q → InRegions (ba.blocks b1) q)
    (hclr : ∀ buf p, (b1.get buf p).isSome → ∀ i < 8, ¬ Wr (ba.at buf + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 i))
    (hs : ∀ x ∈ blocksE g ba b1, ∀ q, InRange x.1 x.2 q → ¬ Wr q → d'.dmem.get? q = d.dmem.get? q)
    (hla : LiveApart σ' d'.dmem) (hl : ∀ x ∈ blocksE g ba b1, 0 < x.2 → x ∈ σ'.live) (he : ∀ j < 200, g' j = g j) :
    BufMem σ0 m0 a g' ba b2 W σ' d' := by
  obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := hb
  have hbl : blocksE g' ba b2 = blocksE g ba b1 := by
    rw [blocksE_stage hst]
    unfold blocksE gbOf
    rw [he 22 (by omega), he 26 (by omega), he 98 (by omega), he 99 (by omega), he 173 (by omega)]
  have hmem : ∀ {x}, x ∈ ba.blocks b1 → x ∈ blocksE g ba b1 := fun hx ↦
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
  have h4 : ∀ x ∈ [gbOf g, (g 98, 864), (g 99, 648), (g 173, 16 * nCols)], ∀ q, InRange x.1 x.2 q →
      d'.dmem.get? q = d.dmem.get? q := fun x hx q hq ↦
    by
    refine hs x ?_ q hq fun hw ↦ ?_
    · exact List.mem_append_left (ba.blocks b1) hx
    · obtain ⟨y, hy, hin⟩ := hWr q hw
      exact (List.pairwise_append.1 (show ([gbOf g, (g 98, 864), (g 99, 648), (g 173, 16 * nCols)] ++ ba.blocks
          b1).Pairwise BlockApart from x5)).2.2
        x hx y hy q hq hin
  refine ⟨by rw [he 95 (by omega)]; exact x1, fun w hw ↦ ?_, fun v hv ↦ ?_, fun x hx h0 ↦ ?_, by rw [hbl]; exact x5, ?_,
      ?_⟩
  · rw [he 98 (by omega)]
    refine PadTail.vecX_of_eq (x2 w hw) fun i hi ↦ h4 (g 98, 864) (by simp) _ ?_
    have h36 : keccakOutputWords = 36 := by decide
    rw [off, add_ofNat_add]
    exact inR _ (by omega)
  · rw [he 99 (by omega)]
    refine PadTail.vecX_of_eq (x3 v hv) fun i hi ↦ h4 (g 99, 648) (by simp) _ ?_
    have h27 : keccakInputWords = 27 := by decide
    rw [off, add_ofNat_add]
    exact inR _ (by omega)
  · rw [hbl] at hx
    obtain ⟨-, f2, -, f4, f5⟩ := x4 x hx h0
    have := hl x hx h0
    exact ⟨this, f2, (hla.2.2 x this).1, f4, f5⟩
  · rw [he 173 (by omega)]
    exact winsAt_of_eq x6 fun q hq ↦ h4 (g 173, 16 * nCols) (by simp) q hq
  · have key : ∀ buf p, p < b1.len buf → ∀ i < 8, InRange (ba.at buf) (8 * b1.len buf) (ba.at buf + BitVec.ofNat 64
      (8 * p) + BitVec.ofNat 64 i) :=
      fun buf p hp i hi ↦ by
        rw [add_ofNat_add]
        exact inR _ (by omega)
    refine bufsAt_stage x7 (fun buf p hp i hi ↦ ?_) (fun buf p hp ↦ ?_) hst
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hp
      have hlt := get_lt hv
      exact hs _ (hmem (at_block ba b1 (by omega))) _ (key buf p hlt i hi) (hclr buf p hp i hi)
    · have hm := hmem (at_block ba b1 (buf := buf) (by omega))
      have hv := hla.2.2 _ (hl _ hm (by show 0 < 8 * _; omega))
      have hn : (ba.at buf).toNat + 8 * b1.len buf ≤ 2 ^ 64 := hv.2.1
      refine ⟨?_, fun i hi ↦ BarFix.mapped hv.1 (key buf p hp i hi)⟩
      unfold NoWrap
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
      omega

omit [Kraken.Labels] in
/-- **The first five windows** are pieces of the stack, `build`'s windows and `split_stack`'s alike. -/
theorem win_col (hM : ModelAt a n wins b) {c : Nat} (hc : c < 5) :
    (winsB a wins).getD c Win.empty = wins.getD c Win.empty ∧ (wins.getD c Win.empty).buf = .stack ∧
      (wins.getD c Win.empty).off + lenOf wins c ≤ n := by
  obtain ⟨⟨b0, bP, h1, h2, rfl⟩, hsz, h5⟩ := hM
  obtain ⟨e1, e2⟩ := split_win h1 c
  rw [show (bufs0 n (stepsOf a)).q.size = n from Array.size_replicate ..] at e2
  exact ⟨(back_clear h1 hsz h5 h2 a.fill c hc).1, e1, e2⟩

end

end

#guard_axioms ProverAsm.Layout.X64.Build.BufMem.fill

end ProverAsm.Layout.X64.Build.Back
