module

public import ProverAsm.Bus.X64.Balance.Build.PushTerms
public import ProverAsm.Bus.X64.Balance.Build.Levels

/-!
# `prove_balance`'s part A, run (776 to 1584)

- `tail_run`: a block's push and store, to the next block's head or past the side's last block;
- `blocks_run`: a side's blocks, from the head of block `b`: past the last one, `SideDone`;
- `side_run`: a side, from its head: its sizes, then its blocks;
- `sides_run`: the three sides: at the levels' cut (1195) the blocks' `Vec` holds the model's `LeafBlock`s of all three
  (`lbsUp a 3 0`), as part B reads them (`blkM`);
- `build_run`: from 776, the end of the samples, through the levels to part B's scan (1584), which reads `lbsUp a 3 0`.

Open premises: `BalanceInputs` (the call of `prove_balance`), `MallocSpec` and `RustAllocSpec` (the allocator),
`MemcpySpec` (the C library), `PushTermsSpec` (the proof of `push_terms`), `LeafBlockGrowOneSpec` (the proof of
`grow_one`).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Bus.Callees (PushTermsSpec)
open ProverAsm.Contract.Bus.BalanceCallees (LeafBlockGrowOneSpec)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

@[expose] public section

theorem lbsUp_length (a : BalanceArgs) (s b : Nat) : (lbsUp a s b).length = (lbsUp a s 0).length + b := by
  simp [lbsUp, lbsSide]

section
variable [Host] {rt : Runtime} {S Sr Sp : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}
  {V : BlkV}

/-- The bounds hold of all three sides' `LeafBlock`s. -/
theorem lbs_ok (h : BalanceInputs rt S σ0 a m0) {lbs : List ProverAsm.Model.Bus.Leaves.LeafBlock}
    (hl : lbs = lbsUp a 3 0) : LbsOk lbs := by
  rw [hl, lbsUp_side]
  exact ⟨lbsUp_length_le h (by decide) le_rfl, lbsUp_ok h (by decide) le_rfl⟩

/-- **Past side `s`**: the next side's head, its `LeafBlock`s those of the sides before it, or after the last side the
levels' cut, the blocks' `Vec` holding all three sides'. -/
def SideDone (rt : Runtime) (S : Nat) (σ0 : RtState) (a : BalanceArgs) (m0 : MachineData) (k s : Nat)
    (st : MachineState) : Prop :=
  (s < 2 ∧ ∃ (V : BlkV) (g : Nat → BitVec 64), V.lbs = lbsUp a (s + 1) 0 ∧
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c915 (s + 1))
      (BaseE rt S σ0 m0 a [] (c915 (s + 1)) (WQ a V (Q915 a V (s + 1)))) g st (rtRel σ0.own)) ∨
  (s = 2 ∧ ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1195
    (BaseB rt S σ0 m0 a c1195 (QL (blkM (lbsUp a 3 0)) none)) g st (rtRel σ0.own))

/-- **The store past a side's last block.** -/
theorem store_done (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 s)
      (BaseE rt S σ0 m0 a [] (c1159 s) (WQB a V s (Q1159 a V s))) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1159 s) (.edge (nxt s) 7 σo wo) lf = true) (hg : hasG (c1159 s) (nxt s) [] (vsN s) lf = true)
    (hc : condIn end40 false lf = true) (hon : onlyR 7 lf = true) (hwc : wordsChk lf.S false (lbW s) = true)
    {st' : MachineState} (hl : lf.Holds ((c1159 s).envAt k g st.data) k st') :
    SideDone rt S σ0 a m0 k s st' := by
  have hAw := (At2.unwqb hA).1
  have hall : (V.push (lbOf a s (g 32).toNat)).lbs = lbsUp a (s + 1) 0 := by
    obtain ⟨-, -, σ, L, -, -, ⟨hq, -⟩⟩ := hAw.p
    obtain ⟨hSQ, -, -, ⟨hb, h1004, -, -, -, h1029, hlb⟩, -⟩ := hq
    have hb1 := last_block h hs hAw hSQ.1 hb h1004 h1029 (cond_of hl.2.1 hc)
    rw [lbsUp_side, show (sideBs a s).length = (g 32).toNat + 1 from hb1.symm, lbsUp_succ, ← hlb]
    rfl
  have h915 : ∀ {s' : Nat}, s = s' → s' < 2 → leafOk (c1159 s) (.edge (c915 (s + 1)) 7 σo wo) lf = true →
      hasG (c1159 s) (c915 (s + 1)) [] w1159vs1 lf = true → SideDone rt S σ0 a m0 k s st' := fun he h2 hok hg =>
    .inl ⟨by omega, _, _, hall, At2.wqS h hS hs hAw (fun hA0 => e1159_915 h hS hA0 hok hg hl) hok hon hwc hl
      (wv_keep hg fun j hj => List.mem_append_right _ (keepS2V_mem _ (List.mem_append_left _ hj)))⟩
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
  · exact h915 rfl (by decide) hok hg
  · exact h915 rfl (by decide) hok hg
  · exact .inr ⟨rfl, _, e1159_1195 h hS (fun _ => lbs_ok h) hAw hok hg hon hc hwc hl⟩

/-- **A block's push and store** (1138 on): the next block's head with one more `LeafBlock`, or past the side. -/
theorem tail_run (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S)
    (hgrow : LeafBlockGrowOneSpec rt Sr) {s : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1138 s)
      (BaseE rt S σ0 m0 a [8] (c1138 s) (WQB a V s (Q1138 a V s))) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (AtStop st' ∨ SideDone rt S σ0 a m0 k s st') ∨
      ∃ (V' : BlkV) (g' : Nat → BitVec 64), V'.lbs.length = V.lbs.length + 1 ∧
        At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1065 s)
          (BaseE rt S σ0 m0 a [8] (c1065 s) (WQB a V' s (Q1065 a V' s))) g' st' (rtRel σ0.own)) st := by
  have hS : fsz ≤ S := by omega
  refine (push_run hp h hSr hgrow hs hA).bind fun st1 h1 => ?_
  rcases h1 with h1 | ⟨p', g1, hA1⟩
  · exact .done _ (.inl (.inl h1))
  refine (step_c1159 (R := SideDone rt S σ0 a m0 k s) hp h hS hs hA1 fun h1 h2 h3 h4 h5 st' hl =>
    store_done h hS hs hA1 h1 h2 h3 h4 h5 hl).mono fun st2 h2 => ?_
  rcases h2 with h2 | ⟨g2, hA2⟩
  · exact .inl (.inr h2)
  · exact .inr ⟨_, g2, by simp [BlkV.push], hA2⟩

/-- **A side's blocks**, from a block's head: a stop, or past the side. -/
theorem blocks_run (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S)
    (hSp : Sp + 112 + fsz ≤ S) (hmal : MallocSpec rt Sr) (hpt : PushTermsSpec rt Sp)
    (hgrow : LeafBlockGrowOneSpec rt Sr) {s : Nat} (hs : s < 3) : ∀ (n : Nat) (V : BlkV) (g : Nat → BitVec 64)
      (st : MachineState), (lbsUp a s (len a s)).length ≤ V.lbs.length + n →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1065 s)
        (BaseE rt S σ0 m0 a [8] (c1065 s) (WQB a V s (Q1065 a V s))) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ SideDone rt S σ0 a m0 k s st') st := by
  have hS : fsz ≤ S := by omega
  intro n
  induction n with
  | zero =>
    intro V g st hn hA
    obtain ⟨-, -, σ, L, -, -, ⟨⟨hq, -⟩, -⟩⟩ := hA.p
    obtain ⟨-, -, -, -, hb, -, -, -, hlb⟩ := hq
    rw [hlb, lbsUp_length a s (len a s), lbsUp_length a s (g 31).toNat] at hn
    omega
  | succ n ih =>
    intro V g st hn hA
    have hcnt : ∀ b ∈ sideBs a s, b.coords.length ≤ r9max := fun b hb =>
      (coords_le16 h s b hb).trans (by unfold r9max; decide)
    refine (step_c1065 hp hmal h hSr hs hcnt hA).bind fun st1 h1 => ?_
    have tail : ∀ {X g1 st1}, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1138 s)
        (BaseE rt S σ0 m0 a [8] (c1138 s) (WQB a ⟨V.p, V.lbs, X⟩ s (Q1138 a ⟨V.p, V.lbs, X⟩ s))) g1 st1
          (rtRel σ0.own) →
        Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ SideDone rt S σ0 a m0 k s st') st1 := fun hA1 =>
      (tail_run hp h hSr hgrow hs hA1).bind fun st2 h2 => by
        rcases h2 with h2 | ⟨V', g2, hlen, hA2⟩
        · exact .done _ h2
        · dsimp only at hlen
          exact ih V' g2 st2 (by omega) hA2
    rcases h1 with h1 | ⟨g1, hA1⟩ | ⟨g1, hA1⟩
    · exact .done _ (.inl h1)
    · exact tail (X := V.X) hA1
    · refine (step_c1094 hp h hS hs hA1).bind fun st2 h2 => ?_
      rcases h2 with h2 | ⟨g2, hA2⟩
      · exact .done _ (.inl h2)
      refine (coords_run hp h hSp hpt hs 16 0 g2 st2 (by omega) hA2).bind fun st3 h3 => ?_
      rcases h3 with h3 | ⟨X, g3, hA3⟩
      · exact .done _ (.inl h3)
      · exact tail hA3

/-- **A side**, from its head: a stop, or past the side. -/
theorem side_run (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S)
    (hSp : Sp + 112 + fsz ≤ S) (hmal : MallocSpec rt Sr) (hpt : PushTermsSpec rt Sp)
    (hgrow : LeafBlockGrowOneSpec rt Sr) {s : Nat} (hs : s < 3) (hV : V.lbs = lbsUp a s 0) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c915 s)
      (BaseE rt S σ0 m0 a [] (c915 s) (WQ a V (Q915 a V s))) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ SideDone rt S σ0 a m0 k s st') st := by
  have hS : fsz ≤ S := by omega
  refine (sizes_run (R := SideDone rt S σ0 a m0 k s) hp h hS hs hV hA fun {lf σo wo} hok hc hg hfo st' hl => ?_).bind
    fun st1 h1 => ?_
  · -- a side with no blocks
    have hz : len a s = 0 := by
      obtain ⟨-, -, σ, L, -, -, ⟨hq, -⟩⟩ := hA.p
      obtain ⟨-, hn⟩ := side915 h hs hA hq.1.1
      have h0 := isZ_eval _ _ true (cond_of hl.2.1 hc)
      simp only [beq_iff_eq] at h0
      change g (cntG s) = 0 at h0
      rw [← hn, h0]; rfl
    have hall : V.lbs = lbsUp a (s + 1) 0 := by
      rw [lbsUp_side, show (sideBs a s).length = 0 from hz]; exact hV
    have h915 : s < 2 → leafOk (c915 s) (.edge (c915 (s + 1)) 7 σo wo) lf = true →
        hasG (c915 s) (c915 (s + 1)) [] w915vs0 lf = true → SideDone rt S σ0 a m0 k s st' := fun h2 hok hg =>
      .inl ⟨h2, V, _, hall, At2.wqF h hS hA (fun hA0 => e915_next h hS h2 hA0 hok hc hg hl) sq_wts hok
        (List.all_eq_true.mpr fun _ _ => rfl) hl hfo
        (wv_keep hg fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (keepSV_mem _ (keepA_sub _ hj))))⟩
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
    · exact h915 (by decide) hok hg
    · exact h915 (by decide) hok hg
    · have := e915_1195 h hS (lbs_ok h hall) hA hok hg hfo hl
      rw [hall] at this
      exact .inr ⟨rfl, _, this⟩
  · rcases h1 with h1 | ⟨g1, hA1⟩
    · exact .done _ (.inr h1)
    · exact blocks_run hp h hSr hSp hmal hpt hgrow hs _ V g1 st1 (Nat.le_add_left _ _) hA1

/-- **The three sides**: from side 0's head to the levels' cut, the blocks' `Vec` holding the model's `LeafBlock`s of
all three sides, or a stop. -/
theorem sides_run (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S)
    (hSp : Sp + 112 + fsz ≤ S) (hmal : MallocSpec rt Sr) (hpt : PushTermsSpec rt Sp)
    (hgrow : LeafBlockGrowOneSpec rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c915 0)
      (BaseE rt S σ0 m0 a [] (c915 0) (WQ a .nil (Q915 a .nil 0))) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1195
      (BaseB rt S σ0 m0 a c1195 (QL (blkM (lbsUp a 3 0)) none)) g' st' (rtRel σ0.own)) st := by
  refine (side_run hp h hSr hSp hmal hpt hgrow (by decide) rfl hA).bind fun st1 h1 => ?_
  rcases h1 with h1 | ⟨-, V1, g1, hV1, hA1⟩ | ⟨h0, -⟩
  · exact .done _ (.inl h1)
  · refine (side_run hp h hSr hSp hmal hpt hgrow (by decide) hV1 hA1).bind fun st2 h2 => ?_
    rcases h2 with h2 | ⟨-, V2, g2, hV2, hA2⟩ | ⟨h0, -⟩
    · exact .done _ (.inl h2)
    · refine (side_run hp h hSr hSp hmal hpt hgrow (by decide) hV2 hA2).mono fun st3 h3 => ?_
      rcases h3 with h3 | ⟨h0, -⟩ | ⟨-, h3⟩
      · exact .inl h3
      · omega
      · exact .inr h3
    · omega
  · omega

/-- **The blocks' `Vec` empty, to side 0's head** (889). -/
theorem step_c889 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c889 (BaseE rt S σ0 m0 a [7, 8] c889 (WQ a .nil (QPA a))) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c915 0)
      (BaseE rt S σ0 m0 a [] (c915 0) (WQ a .nil (Q915 a .nil 0))) g st (rtRel σ0.own)) st := by
  have hw := w889_ok
  have hc := w889_chk
  rw [w889] at hw hc
  simp only [Option.all_some, walkB, leavesOk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true] at hw hc
  exact At2.walk hp hA (cuts := cutsC) (jt := jumpTargets) w889 ⟨ret_edge hw _ _, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e889 h hS hA hw hc hl⟩, trivial⟩

/-- **Part A** (776 to 1584): from the end of the samples to part B's scan over the model's `LeafBlock`s of the three
sides (`lbsUp a 3 0`), or a stop. -/
theorem build_run (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S)
    (hSp : Sp + 112 + fsz ≤ S) (hmal : MallocSpec rt Sr) (hral : RustAllocSpec rt Sr) (hcpy : MemcpySpec Sr)
    (hpt : PushTermsSpec rt Sp) (hgrow : LeafBlockGrowOneSpec rt Sr) {Q : (Nat → BitVec 64) → Prop} {n : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) cB (PSm rt σ0 m0 a Q n 17) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1584
      (BaseB rt S σ0 m0 a c1584 (Q1584 (lbsUp a 3 0) 0)) g' st' (rtRel σ0.own)) st := by
  have hS : fsz ≤ S := by omega
  refine (step_cB hp hmal h hSr hA).bind fun st1 ⟨g1, h1⟩ => ?_
  refine (step_c779 hp h hS h1).bind fun st2 h2 => ?_
  rcases h2 with h2 | ⟨g2, h2⟩
  · exact .done _ (.inl h2)
  refine (step_c781 hp hmal h hSr h2).bind fun st3 h3 => ?_
  rcases h3 with h3 | ⟨g3, h3⟩
  · exact .done _ (.inl h3)
  refine (step_c871 hp hcpy h hSr h3).bind fun st4 h4 => ?_
  rcases h4 with h4 | ⟨g4, h4⟩
  · exact .done _ (.inl h4)
  refine (step_c880 hp hcpy h hSr h4).bind fun st5 ⟨g5, h5⟩ => ?_
  refine (step_c888 hp h hS h5).bind fun st6 ⟨g6, h6⟩ => ?_
  refine (step_c889 hp h hS h6).bind fun st7 ⟨g7, h7⟩ => ?_
  refine (sides_run hp h hSr hSp hmal hpt hgrow h7).bind fun st8 h8 => ?_
  rcases h8 with h8 | ⟨g8, h8⟩
  · exact .done _ (.inl h8)
  refine (levels_run hp hral (blkM_inv _) h hSr h8).mono fun st9 h9 => h9.imp id fun ⟨g9, h9⟩ => ⟨g9, ?_⟩
  exact { h9 with p := by
            obtain ⟨p1, p2, σ, L, p3, p4, hq⟩ := h9.p
            exact ⟨p1, p2, σ, L, p3, p4, Q1584A.blk hq⟩ }

end

end

end ProverAsm.Bus.X64.Balance.Steps
