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
public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Frame

/-!
# A fill of the model's buffers in memory

- `BufMem.fill`: the model's buffers in memory across a fill of the model's, whose bytes `Wr` hold no slot written
before.
- `win_col`: the first five windows are pieces of the stack. `lens_of`: their lengths from the windows' words.
- `wins_done`: a fill of windows of the stack that are not written before it, from the words that it leaves.
  `mem_done`:
the memory's, `bc_done`: the bytecode counters'.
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

omit [Kraken.Labels] in
/-- The windows' lengths from their words. -/
theorem lens_of {x : BitVec 64} {c v : Nat} (h : WinsAt d.dmem x ba W) (hc : c < W.size)
    (hw : WordAt d.dmem (off x (16 * c + 8)) 8 v) :
    (W.getD c Win.empty).len = v := by
  have := (ProverAsm.Bus.X64.wordAt_of_usizeAt (h.2 c hc).1).2.symm.trans hw.2
  rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hc]

/-- The bytes of the windows `cs` of the stack. -/
@[expose] def WinB (ba : BufAddrs) (wins : Array Win) (cs : Nat → Prop) (q : BitVec 64) : Prop :=
    ∃ c, cs c ∧ InRange (colOf ba wins c)
  (8 * lenOf wins c) q

omit [Kraken.Labels] in
/-- A byte of a window, from the stack's start. -/
theorem win_in {c : Nat} {q : BitVec 64} (hc : (wins.getD c Win.empty).off + lenOf wins c ≤ n)
    (hq : InRange (colOf ba wins c) (8 * lenOf wins c) q) :
    ∃ j, 8 * (wins.getD c Win.empty).off ≤ j ∧ j < 8 * ((wins.getD c Win.empty).off + lenOf wins c) ∧ j < 8 * n ∧
        q = ba.q + BitVec.ofNat 64 j := by
  obtain ⟨i, hi, rfl⟩ := inRange_eq hq
  exact ⟨8 * (wins.getD c Win.empty).off + i, by omega, by omega, by omega, add_ofNat_add _ _ _⟩

/-- **A fill of windows of the stack** that are not written before it, from the slots' words that it leaves (`hst`).
-/
theorem wins_done {cs : Nat → Prop} (hq : b1.q.size = n) (hcs : ∀ c, cs c → (wins.getD c Win.empty).buf = .stack ∧
    (wins.getD c Win.empty).off + lenOf wins c ≤ n)
    (hcl : ∀ c, cs c → Clear (wins.getD c Win.empty) b1) (hb : BufMem σ0 m0 a g ba b1 W σ d)
    (hst : Bufs.Stage (slotK d'.dmem ba) b1 b2)
    (hla : LiveApart σ' d'.dmem) (hl : ∀ x ∈ blocksE g ba b1, 0 < x.2 → x ∈ σ'.live) (he : ∀ j < 200, g' j = g j)
    (hs : ∀ x ∈ blocksE g ba b1, ∀ q, InRange x.1 x.2 q → ¬ WinB ba wins cs q → d'.dmem.get? q = d.dmem.get? q) :
    BufMem σ0 m0 a g' ba b2 W σ' d' :=
      by
  have hbk : (ba.q, 8 * n) ∈ ba.blocks b1 := List.mem_append_left _ (by rw [hq]; exact List.mem_cons_self)
  have hnq : 0 < n → ba.q.toNat + 8 * n ≤ 2 ^ 64 := fun h0 ↦
    (hb.fresh _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbk))))
      (by show 0 < 8 * n; omega)).2.2.2.1
  refine hb.fill (Wr := WinB ba wins cs) hst (fun q hx ↦ ?_) (fun buf p hp i hi hx ↦ ?_) hs hla hl he
  · obtain ⟨c, hc, hx⟩ := hx
    obtain ⟨j, -, -, h2, rfl⟩ := win_in (hcs c hc).2 hx
    exact ⟨_, hbk, inR _ h2⟩
  · obtain ⟨c, hc, hx⟩ := hx
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hp
    have hlt := get_lt hv
    obtain ⟨j, h1, h2, h3, he⟩ := win_in (hcs c hc).2 hx
    have h0 : 0 < n := by omega
    have hn := hnq h0
    rw [add_ofNat_add] at he
    cases buf with
    | stack =>
      have hlt : p < n := by rw [← hq]; exact hlt
      have e1 := congrArg BitVec.toNat (show ba.q + BitVec.ofNat 64 (8 * p + i) = _ from he)
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at e1
      refine absurd hp ?_
      rw [hcl c hc .stack p ⟨(hcs c hc).1.symm, by omega, by unfold lenOf at h2; omega⟩]
      exact Bool.false_ne_true
    | word w =>
      have hd := fun hx ↦ (List.pairwise_cons.1 (List.pairwise_cons.1 (List.pairwise_cons.1 (List.pairwise_cons.1
        (List.pairwise_cons.1 hb.apart).2).2).2).2).1
        (ba.words w, 8 * b1.len (.word w)) hx (ba.q + BitVec.ofNat 64 j) (by rw [hq]; exact inR _ h3)
      refine hd ?_ (he ▸ inR _ (by omega))
      refine List.mem_append_left _ (List.mem_map.2 ⟨w, List.mem_range.2 ?_, rfl⟩)
      rcases Nat.lt_or_ge w b1.words.size with h | h
      · exact h
      · change p < (b1.words.getD w #[]).size at hlt
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h] at hlt
        exact absurd hlt (Nat.not_lt_zero _)
    | input w =>
      have hd := fun hx ↦ (List.pairwise_cons.1 (List.pairwise_cons.1 (List.pairwise_cons.1 (List.pairwise_cons.1
        (List.pairwise_cons.1 hb.apart).2).2).2).2).1
        (ba.inputs w, 8 * b1.len (.input w)) hx (ba.q + BitVec.ofNat 64 j) (by rw [hq]; exact inR _ h3)
      refine hd ?_ (he ▸ inR _ (by omega))
      refine List.mem_append_right _ (List.mem_map.2 ⟨w, List.mem_range.2 ?_, rfl⟩)
      rcases Nat.lt_or_ge w b1.inputs.size with h | h
      · exact h
      · change p < (b1.inputs.getD w #[]).size at hlt
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h] at hlt
        exact absurd hlt (Nat.not_lt_zero _)

omit [Kraken.Labels] in
/-- The memory's length, a power of two, is whole blocks when it is a block or more. -/
theorem block_dvd (hκ : a.mem.len = 2 ^ κ) (hle : block ≤ a.mem.len) : block ∣ a.mem.len := by
  have hb10 : block = 2 ^ 10 := by decide
  rw [hκ, hb10] at hle ⊢
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).1 hle)

omit [Kraken.Labels] in
/-- Two of the first five windows share no slot; `b` has written no slot of them. -/
theorem model_clear (hM : ModelAt a n wins b) : (∀ c c', c ≠ c' → Off (wins.getD c Win.empty) (wins.getD c' Win.empty))
    ∧
    ∀ c < 5, Clear (wins.getD c Win.empty) b := by
  obtain ⟨⟨b0, bP, h1, h2, rfl⟩, hsz, h5⟩ := hM
  have hx := back_clear h1 hsz h5 h2 a.fill
  exact ⟨(split_clear h1).1, fun c hc ↦ (hx c hc).1 ▸ (hx c hc).2⟩

omit [Kraken.Labels] in
/-- The stack's length is the model's. -/
theorem model_q (hM : ModelAt a n wins b) : b.q.size = n := by
  have h0 : SameLen b (bcF a (winsB a wins) b) := by
    unfold bcF fillBytecode
    exact ((SameLen.refl b).memF a _).writeRun _ _ _
  exact (h0.1 .stack).symm.trans (model_len hM (winsB a wins)).1

omit [Kraken.Labels] in
/-- After the memory's fill the fifth window is not written, and the stack is as long. -/
theorem memF_clear (hκ : a.mem.len = 2 ^ κ) (hM : ModelAt a n wins b) (hlen : ∀ c < 4, lenOf wins c = a.mem.len) :
    (memF a (winsB a wins) b).q.size = n ∧ Clear (wins.getD 4 Win.empty) (memF a (winsB a wins) b) := by
  obtain ⟨k1, k2⟩ := model_clear hM
  refine ⟨(((SameLen.refl b).memF a (winsB a wins)).1 .stack).trans (model_q hM), ?_⟩
  rw [← (win_col hM (c := 4) (by decide)).1]
  refine mem_clear ?_ (fun c hc ↦ ?_) (fun c hc ↦ ?_) (block_dvd hκ)
  · rw [(win_col hM (c := 4) (by decide)).1]
    exact k2 4 (by decide)
  · rw [(win_col hM (c := 4) (by decide)).1, (win_col hM (c := c) (by omega)).1]
    exact k1 4 c (by omega)
  · rw [(win_col hM (c := c) (by omega)).1]
    exact hlen c hc

/-- **The bytecode counters' fill** from the words that it leaves. -/
theorem bc_done (hκ : a.mem.len = 2 ^ κ) (hM : ModelAt a n wins b) (hlen : ∀ c < 4, lenOf wins c = a.mem.len)
    (hb : BufMem σ0 m0 a g ba (memF a (winsB a wins) b) (winsB a wins) σ d) (hla : LiveApart σ' d'.dmem)
    (hl : ∀ x ∈ blocksE g ba (memF a (winsB a wins) b), 0 < x.2 → x ∈ σ'.live) (he : ∀ j < 200, g' j = g j)
    (hs : ∀ x ∈ blocksE g ba (memF a (winsB a wins) b), ∀ q, InRange x.1 x.2 q → ¬ InRange (colOf ba wins 4)
    (8 * lenOf wins 4) q →
      d'.dmem.get? q = d.dmem.get? q)
    (hw : ∀ i < lenOf wins 4, WordAt d'.dmem (colOf ba wins 4 + BitVec.ofNat 64 (8 * i)) 8
      (kWord ((gPowers a.run.span).getD (a.bytecodeCount.getD i 0) 0)).toNat) :
    BufMem σ0 m0 a g' ba (bcF a (winsB a wins) b) (winsB a wins) σ' d' := by
  obtain ⟨hq, hcl⟩ := memF_clear hκ hM hlen
  refine wins_done (cs := (· = 4)) (wins := wins) hq (fun c hc ↦ by subst hc; exact (win_col hM (by decide)).2)
    (fun c hc ↦ by subst hc; exact hcl) hb ?_ hla hl he
    fun x hx q hq hn ↦ hs x hx q hq fun h ↦ hn ⟨4, rfl, h⟩
  obtain ⟨c1, c2, -⟩ := win_col hM (c := 4) (by decide)
  unfold bcF fillBytecode
  refine Bufs.Stage.writeRun _ fun j hj _ ↦ ?_
  rw [c1] at hj ⊢
  refine slotK_of ?_
  have := hw j hj
  unfold colOf at this
  rw [add_ofNat_add] at this
  rw [c2]
  show WordAt d'.dmem (ba.q + _) 8 _
  rw [Nat.mul_add]
  exact this

/-- **The memory's fill** from the words that it leaves: word `i` of the window `c < 4` is the value `c` of cell `i`.
-/
theorem mem_done (hκ : a.mem.len = 2 ^ κ) (hM : ModelAt a n wins b)
    (hb : BufMem σ0 m0 a g ba b (winsB a wins) σ d) (hla : LiveApart σ' d'.dmem)
    (hl : ∀ x ∈ blocksE g ba b, 0 < x.2 → x ∈ σ'.live) (he : ∀ j < 200, g' j = g j)
    (hs : ∀ x ∈ blocksE g ba b, ∀ q, InRange x.1 x.2 q → ¬ WinB ba wins (· < 4) q → d'.dmem.get? q = d.dmem.get? q)
    (hw : ∀ c < 4, ∀ i < a.mem.len, WordAt d'.dmem (colOf ba wins c + BitVec.ofNat 64 (8 * i)) 8
      (MemoryImage.memVal a.mem (gPowers a.run.span) c i).toNat) :
    BufMem σ0 m0 a g' ba (memF a (winsB a wins) b) (winsB a wins) σ' d' := by
  have hT : ∀ i < a.mem.len, MemTarget (slotK d'.dmem ba) b (winsB a wins) (gPowers a.run.span) a.mem i :=
      fun i hi c hc _ ↦ by
    obtain ⟨c1, c2, -⟩ := win_col hM (c := c) (by omega)
    rw [c1, c2]
    refine slotK_of ?_
    have := hw c hc i hi
    unfold colOf at this
    rw [add_ofNat_add, show MemoryImage.memVal a.mem (gPowers a.run.span) c i = kWord (memValue (gPowers a.run.span)
        a.mem i c hc) by
      simp [MemoryImage.memVal, memValue, Vector.getElem_toArray, Array.getD_eq_getD_getElem?, hc]] at this
    show WordAt d'.dmem (ba.q + _) 8 _
    rw [Nat.mul_add]
    exact this
  refine wins_done (cs := (· < 4)) (wins := wins) (model_q hM) (fun c hc ↦ (win_col hM (by omega)).2)
    (fun c hc ↦ (model_clear hM).2 c (by omega)) hb ?_ hla hl he hs
  unfold memF
  split
  · rename_i h
    exact (fillMemorySmall_stage b _ _ _ h hT).1
  · rename_i h
    exact (fillMemoryLarge_stage 1 (by decide) b _ _ _ (block_dvd hκ (Nat.not_lt.1 h)) hT).1

end

end

#guard_axioms ProverAsm.Layout.X64.Build.BufMem.fill
#guard_axioms wins_done
#guard_axioms mem_done
#guard_axioms bc_done

end ProverAsm.Layout.X64.Build.Back
