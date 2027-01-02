module

public import ProverAsm.Bus.X64.Products.Frame
public import ProverX64V3Clmul.DropGlue.Contract
import ProverAsm.Bus.X64.Products.Kit.Stage
import ProverAsm.Bus.X64.Products.Done.Walks
import all ProverAsm.Bus.X64.Products.Done.Walks
import ProverAsm.Bus.X64.Products.Roots.Proof
import all ProverAsm.Bus.X64.Products.Roots.Proof
import ProverAsm.Bus.X64.Products.Round.Step
import all ProverAsm.Bus.X64.Products.Round.Step
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Scalars
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverX64V3Clmul.Execute.Ends.Basic
import ProverAsm.Runtime.Fragment
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Contract.Bus.Equiv
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Model.Gkr.Products.Walk
import ProverAsm.Heavy

/-!
# The end of `prove_products_with` (1358 to the return)

`done_part`: the result is written, the trees' levels and the three copies of the runs are freed, the registers come back. The stretch allocates nothing and has no other end.
-/

namespace ProverAsm.Bus.X64.Products.Done

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame
open ProverX64V3Clmul.DropGlue
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.KeccakGkr (eraseAll InBlocks)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverAsm.Bus.X64.Products.Begin (eq64 ofNat_word)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

theorem in_off {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ j < n, q = a + BitVec.ofNat 64 j := ⟨_, h, eq_add_off.symm⟩

/-! ## The blocks of the levels, as the drop frees them -/

/-- The blocks of a tree's levels in the drop's order: each level's, then that of their `Vec`. -/
def dropTree (B : Bufs) (g : ProductsArgs) (t : Fin 3) : List (BitVec 64 × Nat) := ((List.range (g.D + 1)).flatMap fun i ↦ (B.level t i).block 24) ++ (B.outer t).block 24

/-- The blocks of the three. -/
def dropAll (B : Bufs) (g : ProductsArgs) : List (BitVec 64 × Nat) := (List.finRange 3).flatMap (dropTree B g)

theorem dropAll_mem {B : Bufs} {g : ProductsArgs} {b : BitVec 64 × Nat} : b ∈ dropAll B g ↔ b ∈ (List.finRange 3).flatMap (B.treeBlocks g) := by
  unfold dropAll dropTree Bufs.treeBlocks
  simp only [List.mem_flatMap, List.mem_append, or_comm]

theorem dropAll_nodup {B : Bufs} {g : ProductsArgs} (h : ((List.finRange 3).flatMap (B.treeBlocks g)).Nodup) : (dropAll B g).Nodup := by
  refine (List.Perm.nodup_iff ?_).mp h
  exact List.Perm.flatMap_left _ fun t _ ↦ List.perm_append_comm

/-- The words of a `Vec`, as the drop reads them. -/
theorem field_at {b : Buf} {d : DataMem} {a : BitVec 64} {n : Nat} (h : b.At d a n) : fieldOf d a 0 = b.cap ∧ ptrOf d a 1 = b.ptr ∧ fieldOf d a 2 = n := by
  have w1 := (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h.cap).2
  have w2 := (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h.ptr).2
  have w3 := (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h.len).2
  refine ⟨?_, ?_, w3⟩
  · unfold fieldOf
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
    exact w1
  · unfold ptrOf
    rw [show fieldOf d a 1 = b.ptr.toNat from w2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem vecFree_at {b : Buf} {d : DataMem} {a : BitVec 64} {n : Nat} (h : b.At d a n) : vecFree d a = (b.block 24).map (·.1) := by
  obtain ⟨h1, h2, -⟩ := field_at h
  unfold vecFree Buf.block
  rw [h1, h2]
  split <;> rfl

/-- **The drop frees a tree's blocks.** -/
theorem tree_free {g : ProductsArgs} {m0 m : MachineData} {B : Bufs} {o n : Nat} {t : Fin 3} (h : TreeAt g m0 B o n t m) : vecVecFree m.dmem (gf m0 o) = (dropTree B g t).map (·.1) := by
  obtain ⟨-, h2, h3⟩ := field_at h.outer
  unfold vecVecFree arrayFree dropTree
  rw [h2, h3, List.map_append, List.map_flatMap, vecFree_at h.outer]
  congr 1
  refine List.flatMap_congr fun i hi ↦ ?_
  obtain ⟨xs, h4, -⟩ := h.levels i (by have := List.mem_range.mp hi; omega)
  exact vecFree_at h4

section
variable [Host] {rt : Runtime} {S Sr Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {B : Bufs} {P : Buf} {R : MachineState → Prop}

/-- The block of the copy of the runs of tree `t`. -/
abbrev runB (B : Bufs) (g : ProductsArgs) (t : Fin 3) : List (BitVec 64 × Nat) := (Buf.mk (B.runs t) (g.leaves t).ones.length).block 16

/-- **The levels are freed, and the copies of the runs of the first `n` trees**: the result is written, with the point `z` in the buffer `P` and the values `vs`. -/
structure Left (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (B : Bufs) (P : Buf)
    (z vs : List E) (sp : Sponge) (bytes : List UInt8) (n : Nat) (m : MachineData) : Prop where
  kept : KeptAt rt S σ T pool wp tb cell sc (depth m0) (taken g) (g.regions m0) m0 σ' lines (((List.finRange 3).drop n).flatMap (runB B g) ++ B.proof.block 1 ++ P.block 24) m
  rbp : reg m .rbp = rspOf m0 - 8#64
  runLen : ∀ t, FW m0 m (runLenOff t) (g.leaves t).ones.length
  runPtr : ∀ t, FW m0 m (runPtrOff t) (B.runs t).toNat
  point : P.At m.dmem (reg m0 .rdi) z.length ∧ EsAt m.dmem P.ptr z
  values : EsAt m.dmem (off (reg m0 .rdi) 24) vs
  transcript : TranscriptIn σ' m.dmem (reg m0 .rdx) g.ps sp bytes B.proof

local notation "Left'" => Left rt S σ T pool wp tb cell sc g m0
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

omit [Host] in
theorem res_mem : (reg m0 .rdi, 96) ∈ Kit.written g m0 := List.mem_append_left _ (.head _)

/-- **The state goes on** with fewer blocks. -/
theorem Left.keep {σ'' : RtState} {z vs : List E} {sp : Sponge} {bytes : List UInt8} {n n' : Nat} {m m' : MachineData} {L : List (Nat × Nat)} (H : Home') (hpl : ∀ b ∈ psRest g, b ∈ σ.live) (hvs : vs.length = 3)
    (h : Left' σ' lines B P z vs sp bytes n m)
    (hk : KeptAt rt S σ T pool wp tb cell sc (depth m0) (taken g) (g.regions m0) m0 σ'' lines (((List.finRange 3).drop n').flatMap (runB B g) ++ B.proof.block 1 ++ P.block 24) m') (hb : reg m' .rbp = reg m .rbp)
    (hf : FrSame m0 L m.dmem m'.dmem) (hc : ((fixedOffs.all fun o ↦ clear L o && Nat.ble (o + 8) 3072)) = true) (ho : OwnSame (B.proof.block 1 ++ P.block 24) m.dmem m'.dmem)
    (hw : ∀ q, InRegions (Kit.written g m0) q → m'.dmem.get? q = m.dmem.get? q) : Left' σ'' lines B P z vs sp bytes n' m' := by
  have w : ∀ {o v : Nat}, o ∈ fixedOffs → FW m0 m o v → FW m0 m' o v := fun hm hx ↦ hf.word (clears hc hm).1 (clears hc hm).2 hx
  have ar : Ag m.dmem m'.dmem (reg m0 .rdi) 96 := fun i hi ↦ hw _ ⟨_, res_mem, inRange_lt' hi⟩
  refine ⟨hk, hb.trans h.rbp, fun t ↦ w (by revert t; decide) (h.runLen t), fun t ↦ w (by revert t; decide) (h.runPtr t), ⟨h.point.1.keep (ar.head (by decide)), ?_⟩, ?_, ?_⟩
  · exact Ag.es h.point.2 (Buf.ag ho (fun x hx ↦ List.mem_append_right _ hx) h.point.1.le)
  · exact Ag.es h.values (ar.part (o := 24) (by rw [hvs]))
  · have inl : ∀ b ∈ B.proof.block 1, b ∈ ((List.finRange 3).drop n').flatMap (runB B g) ++ B.proof.block 1 ++ P.block 24 := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
    have spl : ∀ b ∈ ({ g.ps.heap with proof := B.proof } : TranscriptTier.PsHeap).blocks, b ∈ B.proof.block 1 ∨ b ∈ psRest g := fun b hb ↦ by
      unfold TranscriptTier.PsHeap.blocks at hb
      rw [List.append_assoc] at hb
      exact List.mem_append.mp hb
    refine TranscriptIn.keep h.transcript (fun q ⟨r, hr, hq⟩ ↦ ?_) fun b hb ↦ (spl b hb).elim (fun hb ↦ hk.own.live b (inl b hb)) fun hb ↦ psRest_live H (fun b hb ↦ List.mem_append_right _ hb) hpl hk b hb
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hw q ⟨_, (psIn g m0).state, hq⟩
    · exact (spl r hr).elim (fun hb ↦ ho r (List.mem_append_left _ hb) q hq) fun hb ↦ hw q ⟨r, List.mem_append_right _ hb, hq⟩

/-- **The copy of a tree's runs is freed**, if it has a block. -/
theorem free_run (H : Home') (hp : Placed productsCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hpl : ∀ b ∈ psRest g, b ∈ σ.live) {z vs : List E} (hvs : vs.length = 3) {sp : Sponge} {bytes : List UInt8} {t : Fin 3}
    (h : Left' σ' lines B P z vs sp bytes t.val st.data) {i ret : Nat} {S0 S1 : SState}
    (hw : NativeRustcX64.Sym.run productsCode jumpTargets cuts (atFree i (runLenOff t) (runPtrOff t) ret).i (atFree i (runLenOff t) (runPtrOff t) ret).S =
      some [⟨[(.cmp .eq .W64 (.var 20) (.lit 0), true)], S0, .at ret⟩, ⟨[(.cmp .eq .W64 (.var 20) (.lit 0), false)], S1, .call "free" ret⟩])
    (h0 : QuietLeaf S0 8 [] = true ∧ S0.reg .rbp = some (.var 19)) (h1 : S1.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ S1.reg .rbp = some (.var 19) ∧ S1.reg .rdi = some (.var 21) ∧ writesWithin S1 [(0, 0, 8)] = true)
    (hpc : st.pc = Host.addrOf (k + i)) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + ret) → Left' σ'' lines B P z vs sp bytes (t.val + 1) st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hk := h.kept
  have w1 := h.runLen t
  have w2 := h.runPtr t
  have hN : (g.leaves t).ones.length < 2 ^ 64 := w1.2 ▸ wordOf_lt_pow _ _ 8
  have hd : (List.finRange 3).drop t.val = t :: (List.finRange 3).drop (t.val + 1) := by
    have := List.drop_eq_getElem_cons (l := List.finRange 3) (i := t.val) (by simp)
    simpa using this
  have hrs : (atFree i (runLenOff t) (runPtrOff t) ret).regions (ghosts m0 [gotAddr "free", reg st.data .rbp, BitVec.ofNat 64 (g.leaves t).ones.length, B.runs t]) = frameReg m0 :: [(gotAddr "free", 8)] := rfl
  have hsy : "free" ∈ runtimeSyms := by decide +kernel
  have hseen : ∀ r ∈ [(gotAddr "free", 8)], Seen S m0 st.data.dmem r := fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H hk hsy
  have hpw : [(gotAddr "free", 8)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := List.pairwise_singleton _ _
  refine tmpl_walk H hk hp hw hrs hseen hpw hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_) (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') ⟨trivial, rfl, trivial⟩ hr
    ⟨fun st1 hl1 hs1 ↦ ?_, fun st1 hl1 hs1 ↦ ?_, trivial⟩
  · simp only [atFree, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact (hk.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · rfl
  · simp only [atFree, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · rw [base_at (i := 0) hrs rfl, BitVec.add_zero]
      exact got_label hk hsy
    · exact frame_in H hrs (ByteWord.ofNat w1)
    · exact frame_in H hrs (ByteWord.of w2 rfl)
  · rw [List.mem_singleton.mp hp']
    exact base_at (i := 0) hrs rfl
  all_goals
    have e := eq64 (show CmpOp.eq.apply .W64 (BitVec.ofNat 64 (g.leaves t).ones.length) (BitVec.ofNat 64 0) = _ from hl1.2.1.1)
    have e0 : BitVec.ofNat 64 (g.leaves t).ones.length = BitVec.ofNat 64 0 ↔ (g.leaves t).ones.length = 0 := by
      rw [← BitVec.toNat_inj, ofNat_word hN, BitVec.toNat_ofNat, Nat.zero_mod]
  · have hb : runB B g t = [] := by rw [runB, Buf.block, ite_eq_left (e0.mp (of_decide_eq_true e.symm))]
    obtain ⟨q1, -⟩ := id h0
    simp only [QuietLeaf, Bool.and_eq_true, decide_eq_true_eq] at q1
    obtain ⟨hk1, hf1, hq1⟩ := tmpl_leaf H hk hrs hseen hpw hl1 q1.1 (f' := depth m0) (by omega) q1.2.1 (fun _ hp' ↦ by cases hp')
    have hq : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hq1 q hq fun _ hp' ↦ by cases hp'
    rw [hd, List.flatMap_cons, hb, List.nil_append] at hk1
    exact cont st1 σ' hl1.2.2 (h.keep H hpl hvs hk1 (tmpl_reg hl1 h0.2) hf1 (by decide) (fun b hb q hq' ↦ hq q (hk.own_stk H (by
      rw [List.append_assoc]; exact List.mem_append_right _ hb) hq')) fun q hq' ↦ hq q fun hx ↦ H.stk_blocks hx (inl_reg hq')) hs1
  · have hb : runB B g t = [(B.runs t, 16 * (g.leaves t).ones.length)] := by
      rw [runB, Buf.block, ite_eq_right fun h ↦ of_decide_eq_false e.symm (e0.mpr h)]
    obtain ⟨hk1, hf1, hq1⟩ := tmpl_leaf H hk hrs hseen hpw hl1 h1.1 (f' := depth m0 + 8) (by omega) h1.2.2.2 (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact .inl ⟨rfl, by decide⟩)
    have hq : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hq1 q hq fun p hp' hne ↦ absurd (by rw [List.mem_singleton.mp hp']) hne
    have hown : ((List.finRange 3).drop t.val).flatMap (runB B g) ++ B.proof.block 1 ++ P.block 24 =
        (B.runs t, 16 * (g.leaves t).ones.length) :: (((List.finRange 3).drop (t.val + 1)).flatMap (runB B g) ++ B.proof.block 1 ++ P.block 24) := by rw [hd, List.flatMap_cons, hb]; rfl
    have hnd := List.nodup_cons.mp (hown ▸ own_nodup hk)
    refine free_step H hfree hSr hk1 (b := (B.runs t, 16 * (g.leaves t).ones.length)) (by rw [hown]; exact List.mem_cons_self) hl1.2.2.1 (tmpl_reg hl1 h1.2.2.1) hs1 fun st2 σ'' hk2 ha ↦ ?_
    have hsub : ∀ b ∈ ((List.finRange 3).drop (t.val + 1)).flatMap (runB B g) ++ B.proof.block 1 ++ P.block 24,
        b ∈ (((List.finRange 3).drop t.val).flatMap (runB B g) ++ B.proof.block 1 ++ P.block 24).filter (· ∉ [(B.runs t, 16 * (g.leaves t).ones.length)]) := fun b hb' ↦
      List.mem_filter.mpr ⟨by rw [hown]; exact List.mem_cons_of_mem _ hb', decide_eq_true fun hx ↦ hnd.1 (List.mem_singleton.mp hx ▸ hb')⟩
    have core : ∀ b ∈ B.proof.block 1 ++ P.block 24, b ∈ ((List.finRange 3).drop (t.val + 1)).flatMap (runB B g) ++ B.proof.block 1 ++ P.block 24 := fun b hb ↦ by rw [List.append_assoc]; exact List.mem_append_right _ hb
    exact cont st2 σ'' (ha.pc.trans hl1.2.2.2) (h.keep H hpl hvs (hk2.sub hsub hnd.2) ((ha.regs .rbp rfl).trans (tmpl_reg hl1 h1.2.1)) ((hf1.trans ha.frame).mono (L' := [(0, 0)]) rfl) (by decide)
      (fun b hb' q hq' ↦ (ha.blocks b (hsub b (core b hb')) q hq').trans (hq q (hk.own_stk H (by rw [hown]; exact List.mem_cons_of_mem _ (core b hb')) hq')))
      fun q hq' ↦ (ha.written q hq' id).trans (hq q fun hx ↦ H.stk_blocks hx (inl_reg hq'))) ha.reach

/-- **The result is written and the levels are dropped** (1358 to 1378). -/
theorem write_drop (H : Home') (hp : Placed productsCode k) (hdrop : VecVec3DropSpecH rt Sd) (hSd : Sd + 3184 ≤ S) (hpl : ∀ b ∈ psRest g, b ∈ σ.live)
    (hap : (Kit.written g m0).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) {s : GkrState} {sp : Sponge} {bytes : List UInt8}
    (h : EndHead rt S σ T pool wp tb cell sc g m0 s sp bytes σ' lines B P st.data) (hpc : st.pc = Host.addrOf (k + 1358)) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + 1378) → Left' σ'' lines B P s.point s.values sp bytes 0 st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hk := (kept_body H).mp h.kept
  obtain ⟨v1, v2⟩ := h.values
  obtain ⟨p1, p2, p3, p4, p5⟩ := h.pointLen
  have hN : s.point.length < 2 ^ 64 := by omega
  let vs : List (BitVec 64) := [reg m0 .rdi, rspOf m0 - 8#64, BitVec.ofNat 64 P.cap, P.ptr, BitVec.ofNat 64 s.point.length, lwk 0 (s.values.getD 0 0), lwk 1 (s.values.getD 0 0), lwk 2 (s.values.getD 0 0),
    lwk 0 (s.values.getD 1 0), lwk 1 (s.values.getD 1 0), lwk 2 (s.values.getD 1 0), lwk 0 (s.values.getD 2 0), lwk 1 (s.values.getD 2 0), lwk 2 (s.values.getD 2 0)]
  have hrs : atDone.regions (ghosts m0 vs) = frameReg m0 :: [(reg m0 .rdi, 96)] := rfl
  have sres : Seen S m0 st.data.dmem (reg m0 .rdi, 96) := rw_seen H hk res_mem (Nat.zero_lt_succ 95)
  have hseen : ∀ r ∈ [(reg m0 .rdi, 96)], Seen S m0 st.data.dmem r := fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact sres
  have b1 : (atDone.envAt k (ghosts m0 vs) st.data).base 1 = reg m0 .rdi := base_at (i := 0) hrs rfl
  have p0 : (Sym.ptr 1 0).eval (atDone.envAt k (ghosts m0 vs) st.data) = reg m0 .rdi := by
    show Env.base _ 1 + BitVec.ofInt 64 0 = _
    rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine tmpl_walk H hk hp wDone hrs hseen (List.pairwise_singleton _ _) hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun p hp' ↦ ?_) ⟨rfl, trivial⟩ hr
    ⟨fun st1 hl hr1 ↦ ?_, trivial⟩
  · simp only [atDone, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact (hk.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact h.rbp
    · exact h.rax
    · exact h.r15
  · rcases List.mem_append.mp hw' with hw' | hw'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl
      · exact frame_in H hrs (.ofNat p1)
      · refine frame_in H hrs ?_
        rw [p0]
        exact .of h.fixed.result rfl
    · refine run8_in H hrs (o := 2944) (v := 23) (n := 9) (fun i hi ↦ ?_) w hw'
      have := es_frame v2 (e := i / 3) (m := i % 3) (by omega) (Nat.mod_lt _ (by decide))
      rw [show 24 * (i / 3) + 8 * (i % 3) = 8 * i by omega] at this
      interval_cases i <;> exact .of this rfl
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hp'
    refine frame_bound H (n := frameSize) (by show (atDone.regions _)[0]? = _; rw [hrs]; rfl) (by decide) ?_ ?_ <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl <;> decide)
  have hl' : Leaf.Holds (atDone.envAt k (ghosts m0 vs) st.data) k _ st1 := hl
  obtain ⟨k1, f1, g1⟩ := tmpl_leaf H hk hrs hseen (List.pairwise_singleton _ _) hl' (show wDone.S0.reg .rsp = some (.ptr 0 (0 : Nat)) by decide +kernel) (f' := depth m0 + 8) (by omega)
    (lim := [(0, 0, 8), (0, 496, 520), (1, 0, 96)]) (by decide +kernel) (fun p hp' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact .inl ⟨rfl, by decide⟩
      · exact .inl ⟨rfl, by decide⟩
      · refine .inr ⟨by decide, fun b n hb ↦ ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (reg m0 .rdi, 96) = some (b, n) from hb))
        exact ⟨le_rfl, fun q hq ↦ .inl ⟨_, res_mem, hq⟩⟩)
  have out : ∀ q, ¬ scratchRet m0 S q → ¬ InRange (reg m0 .rdi) 96 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦ g1 q h1 fun p hp' hne b n hb ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd rfl hne
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (reg m0 .rdi, 96) = some (b, n) from hb))
      exact fun hx ↦ h2 ((inRange_iff sres.noWrap).mpr (by simp only at hx ⊢; omega))
  have ob : OwnSame (B.blocks g ++ P.block 24) st.data.dmem st1.data.dmem := fun b hb q hq ↦ out q (hk.own_stk H hb hq) fun hx ↦ hk.own_rw H hb hq ⟨_, res_mem, hx⟩
  have tin : ∀ u, ∀ x ∈ B.treeBlocks g u, x ∈ B.blocks g ++ P.block 24 := fun u x hx ↦ List.mem_append_left _ (List.mem_append_left _ (Roots.tree_mem u x hx))
  have trees := fun u ↦ (h.trees u).keep (m' := st1.data) (by
    have := (f1.ag (o := 2624) (n := 72) (by decide) (by decide)).part (o := 24 * u.val) (k := 24) (by omega)
    rwa [off, ← gf_add] at this) ob (tin u)
  have hdi : reg st1.data .rdi = gf m0 2624 := (tmpl_reg hl' (show wDone.S0.reg .rdi = some (.ptr 0 2632) by decide +kernel)).trans (frame_ptr H hrs 2624)
  have rw1 := fun {o : Nat} {v : Sym} (hx : hasWord atDone wDone.S0 1 o v = true) ↦ leaf_word hl.1 hx (show (atDone.regions (ghosts m0 vs))[1]? = some (reg m0 .rdi, 96) from rfl)
  have hnd := own_nodup k1
  have hnd' : (B.runBlocks g ++ (List.finRange 3).flatMap (B.treeBlocks g) ++ B.proof.block 1 ++ P.block 24).Nodup := hnd
  have dnd : (dropAll B g).Nodup := dropAll_nodup (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd').1).1).2.1
  have din : ∀ b ∈ dropAll B g, b ∈ B.blocks g ++ P.block 24 := fun b hb ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (dropAll_mem.mp hb)))
  have hdep := H.depth
  have gfs : ∀ i < 72, scratchRet m0 S (gf m0 2624 + BitVec.ofNat 64 i) := fun i hi ↦ by rw [← gf_add]; exact H.slot_stk (by omega)
  refine rt_step H (hdrop σ' (dropAll B g)) hSd k1 hl.2.2.1 (fun hrt hcr ↦ ?_) hr1 fun m' ⟨⟨σ'', hpost, hlive, hdf⟩, hh⟩ ↦ ?_
  · rw [hdi]
    have at3 : ∀ j (hj : j < 3), gf m0 2624 + BitVec.ofNat 64 (24 * j) = gf m0 (2624 + 24 * j) := fun j _ ↦ (gf_add _ _ _).symm
    refine ⟨fun j hj ↦ ?_, hrt, hcr, fun o ho ↦ ?_, fun o ho l hl' i hi hx ↦ ?_, ?_, dnd, fun b hb ↦ ⟨k1.own.live b (din b hb), (own_live k1 (din b hb)).2.2.2.2.1⟩, fun b hb i hi ↦ ⟨fun o ho hx ↦ ?_, fun hx ↦ ?_⟩, fun r hr ↦ ?_⟩
    · obtain ⟨h1, -, h3⟩ := field_at (trees ⟨j, hj⟩).outer
      rw [at3 j hj]
      show fieldOf _ _ 2 ≤ fieldOf _ _ 0
      rw [h1, h3]
      exact (trees ⟨j, hj⟩).outer.le
    · rw [List.mem_singleton.mp ho]
      exact ⟨fun i hi ↦ k1.stk_map H (gfs i hi), gf_wrap H (show 2624 + 72 ≤ 3072 by decide), fun i hi ↦ ⟨fun hx ↦ k1.stk_rt H (gfs i hi) (.inl hx), fun hx ↦ by
        rw [← gf_add] at hx; exact gf_ret H k1.rsp hSd (by omega) hx⟩⟩
    · rw [List.mem_singleton.mp ho] at hx
      obtain ⟨j, hj, e⟩ : ∃ j < 72, gotAddr l + BitVec.ofNat 64 i = gf m0 2624 + BitVec.ofNat 64 j := in_off hx
      exact H.rt.2.2.2.2.2 l hl' i hi (by rw [e]; exact gfs j hj)
    · have e0 := tree_free (trees 0)
      have e1 := tree_free (trees 1)
      have e2 := tree_free (trees 2)
      show (dropAll B g).map (·.1) = (List.range 3).flatMap fun j ↦ vecVecFree st1.data.dmem (gf m0 2624 + BitVec.ofNat 64 (24 * j))
      unfold dropAll
      rw [List.map_flatMap]
      show (dropTree B g 0).map (·.1) ++ ((dropTree B g 1).map (·.1) ++ ((dropTree B g 2).map (·.1) ++ [])) = vecVecFree st1.data.dmem (gf m0 2624 + BitVec.ofNat 64 (24 * 0)) ++
        (vecVecFree st1.data.dmem (gf m0 2624 + BitVec.ofNat 64 (24 * 1)) ++ (vecVecFree st1.data.dmem (gf m0 2624 + BitVec.ofNat 64 (24 * 2)) ++ []))
      rw [at3 0 (by decide), at3 1 (by decide), at3 2 (by decide), ← e0, ← e1, ← e2]
      rfl
    · rw [List.mem_singleton.mp ho] at hx
      obtain ⟨j, hj, e⟩ : ∃ j < 72, b.1 + BitVec.ofNat 64 i = gf m0 2624 + BitVec.ofNat 64 j := in_off hx
      exact k1.own_stk H (din b hb) (inRange_lt' hi) (by rw [e]; exact gfs j hj)
    · exact k1.own_stk H (din b hb) (inRange_lt' hi) (stk_ret H (k1.callee_ret H (by omega) (by omega) hx))
    · obtain ⟨j, hj, hr⟩ := List.mem_flatMap.mp hr
      have hj := List.mem_range.mp hj
      rw [at3 j hj] at hr
      obtain ⟨h1, h2, h3⟩ := field_at (trees ⟨j, hj⟩).outer
      unfold vecVecReads at hr
      rw [h2, h3, ite_eq_right (Nat.succ_ne_zero _)] at hr
      have hle := (trees ⟨j, hj⟩).outer.le
      rw [List.mem_singleton.mp hr]
      refine ⟨((B.outer ⟨j, hj⟩).ptr, 24 * (B.outer ⟨j, hj⟩).cap), dropAll_mem.mpr (List.mem_flatMap.mpr ⟨⟨j, hj⟩, List.mem_finRange _, List.mem_append_left _ (by
        rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_cons_self)⟩), le_rfl, by simp only; omega⟩
  · have hle := k1.la.2.1
    have hpos : ∀ x ∈ dropAll B g, 0 < x.2 := fun b hb ↦ (own_live k1 (din b hb)).2.2.2.2.1
    have hspl := List.nodup_append.mp hnd'
    have hspl2 := List.nodup_append.mp hspl.1
    have hspl3 := List.nodup_append.mp hspl2.1
    have how : ∀ b ∈ ((List.finRange 3).drop 0).flatMap (runB B g) ++ B.proof.block 1 ++ P.block 24, b ∈ B.blocks g ++ P.block 24 ∧ b ∉ dropAll B g := fun b hb ↦ by
      rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_append.mp hb with hb | hb
        · exact ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb)), fun hx ↦ hspl3.2.2 b hb b (dropAll_mem.mp hx) rfl⟩
        · exact ⟨List.mem_append_left _ (List.mem_append_right _ hb), fun hx ↦ hspl2.2.2 b (List.mem_append_right _ (dropAll_mem.mp hx)) b hb rfl⟩
      · exact ⟨List.mem_append_right _ hb, fun hx ↦ hspl.2.2 b (List.mem_append_left _ (List.mem_append_right _ (dropAll_mem.mp hx))) b hb rfl⟩
    have hn' : (((List.finRange 3).drop 0).flatMap (runB B g) ++ B.proof.block 1 ++ P.block 24).Nodup :=
      List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hspl3.1, hspl2.2.1, fun a ha b hb ↦ hspl2.2.2 a (List.mem_append_left _ ha) b hb⟩, hspl.2.1, fun a ha b hb ↦ hspl.2.2 a
        ((List.mem_append.mp ha).elim (fun ha ↦ List.mem_append_left _ (List.mem_append_left _ ha)) (List.mem_append_right _)) b hb⟩
    refine ⟨σ'', _, _, dropAll B g, [], _, [], hpost, hh, hdf, fun b ↦ by rw [hlive, ProverX64V3Clmul.Execute.Ends.mem_eraseAll_iff hle hpos]; simp, din, fun q hq ↦ .inl hq, fun q hq _ ↦ hq, fun q hq ↦ hq,
      fun _ hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ .inl (how b hb), hn', fun st2 e hk2 ha ↦ ?_⟩
    subst e
    have keep2 : OwnSame (B.proof.block 1 ++ P.block 24) st.data.dmem st2.data.dmem := fun b hb q hq ↦ by
      have hm := how b (by rw [List.append_assoc]; exact List.mem_append_right _ hb)
      exact (ha.blocks b (List.mem_filter.mpr ⟨hm.1, decide_eq_true hm.2⟩) q hq).trans (ob b hm.1 q hq)
    have ares : Ag st1.data.dmem st2.data.dmem (reg m0 .rdi) 96 := fun i hi ↦ ha.written _ ⟨_, res_mem, inRange_lt' hi⟩ id
    have w : ∀ {o v : Nat}, o ∈ fixedOffs → FW m0 st.data o v → FW m0 st2.data o v := fun hm hx ↦ (ha.frame.ag rfl (clears (L := []) (by decide) hm).2).word
      (f1.word (clears (by decide) hm).1 (clears (L := frOf [(0, 0, 8), (0, 496, 520), (1, 0, 96)]) (by decide) hm).2 hx)
    have u0 := rw1 (o := 0) (v := .var 20) (by decide +kernel)
    have u1 := rw1 (o := 8) (v := .var 21) (by decide +kernel)
    have u2 := rw1 (o := 16) (v := .var 22) (by decide +kernel)
    rw [BitVec.add_zero] at u0
    refine cont st2 σ'' (ha.pc.trans hl.2.2.2) ⟨hk2, (ha.regs .rbp rfl).trans (tmpl_reg hl' (show wDone.S0.reg .rbp = some (.var 19) by decide +kernel)), fun t ↦ w (by revert t; decide) (h.fixed.runLen t),
      fun t ↦ w (by revert t; decide) (h.fixed.runPtr t), ⟨?_, ?_⟩, ?_, ?_⟩ ha.reach
    · have : P.At st1.data.dmem (reg m0 .rdi) s.point.length := ⟨ProverAsm.Bus.X64.usizeAt_of_wordAt (ofNat_word (show P.cap < 2 ^ 64 by omega) ▸ u0) (by omega), ProverAsm.Bus.X64.usizeAt_of_wordAt u1 P.ptr.isLt,
        ProverAsm.Bus.X64.usizeAt_of_wordAt (ofNat_word hN ▸ u2) hN, p2, p3, p4, p5⟩
      exact this.keep (ares.head (by decide))
    · exact Ag.es h.point (Buf.ag keep2 (fun x hx ↦ List.mem_append_right _ hx) p2)
    · have hw24 : NoWrap (off (reg m0 .rdi) 24) (24 * s.values.length) := by
        have : (reg m0 .rdi).toNat + 96 ≤ 2 ^ 64 := sres.noWrap
        unfold NoWrap
        rw [off, toNat_add_ofNat _ _ (by omega), v1]
        omega
      refine Ag.es (esAt_of_words hw24 fun e he m hm ↦ ?_) (ares.part (o := 24) (by rw [v1]))
      rw [v1] at he
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      interval_cases e <;> interval_cases m
      exacts [rw1 (o := 24) (v := .var 23) (by decide +kernel), rw1 (o := 32) (v := .var 24) (by decide +kernel), rw1 (o := 40) (v := .var 25) (by decide +kernel), rw1 (o := 48) (v := .var 26) (by decide +kernel),
        rw1 (o := 56) (v := .var 27) (by decide +kernel), rw1 (o := 64) (v := .var 28) (by decide +kernel), rw1 (o := 72) (v := .var 29) (by decide +kernel), rw1 (o := 80) (v := .var 30) (by decide +kernel),
        rw1 (o := 88) (v := .var 31) (by decide +kernel)]
    · -- The result is none of the `ProverState` and its blocks.
      have hps := psIn g m0
      have far : ∀ r ∈ (reg m0 .rdx, TranscriptTier.psSize) :: psRest g, ∀ q, InRange r.1 r.2 q → ¬ InRange (reg m0 .rdi) 96 q := fun r hr q hq hx ↦ by
        have hm : r ∈ Kit.written g m0 := (List.mem_cons.mp hr).elim (fun e ↦ e ▸ hps.state) fun hr ↦ List.mem_append_right _ hr
        have h1 := (List.pairwise_cons.mp hap).1 r ((List.mem_cons.mp hr).elim (fun e ↦ e ▸ .tail _ (.head _)) fun hr ↦ .tail _ (.tail _ hr))
        exact not_both_of_apart h1 sres.noWrap (H.regs r (List.mem_append_left _ hm)).1.1 hx hq
      have spl : ∀ b ∈ ({ g.ps.heap with proof := B.proof } : TranscriptTier.PsHeap).blocks, b ∈ B.proof.block 1 ∨ b ∈ psRest g := fun b hb ↦ by
        unfold TranscriptTier.PsHeap.blocks at hb
        rw [List.append_assoc] at hb
        exact List.mem_append.mp hb
      have wr : ∀ r ∈ (reg m0 .rdx, TranscriptTier.psSize) :: psRest g, ∀ q, InRange r.1 r.2 q → st2.data.dmem.get? q = st.data.dmem.get? q := fun r hr q hq ↦ by
        have hm : r ∈ Kit.written g m0 := (List.mem_cons.mp hr).elim (fun e ↦ e ▸ hps.state) fun hr ↦ List.mem_append_right _ hr
        exact (ha.written q ⟨r, hm, hq⟩ id).trans (out q (fun hx ↦ H.stk_blocks hx (inl_reg ⟨r, hm, hq⟩)) (far r hr q hq))
      refine TranscriptIn.keep h.transcript (fun q ⟨r, hr, hq⟩ ↦ ?_) fun b hb ↦ (spl b hb).elim (fun hb ↦ hk2.own.live b (List.mem_append_left _ (List.mem_append_right _ hb))) fun hb ↦
        psRest_live H (fun b hb ↦ List.mem_append_right _ hb) hpl hk2 b hb
      rcases List.mem_cons.mp hr with rfl | hr
      · exact wr _ (.head _) q hq
      · exact (spl r hr).elim (fun hb ↦ keep2 r (List.mem_append_left _ hb) q hq) fun hb ↦ wr r (.tail _ hb) q hq

/-- **The registers come back and the function returns.** -/
theorem leave (H : Home') (hp : Placed productsCode k) {z vs : List E} {sp : Sponge} {bytes : List UInt8} (h : Left' σ' lines B P z vs sp bytes 3 st.data) (hpc : st.pc = Host.addrOf (k + 1392))
    (hr : Reaches s0 st)
    (cont : ∀ st', Back rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ' (B.proof.block 1 ++ P.block 24) st' → (∀ q, st'.data.dmem.get? q = st.data.dmem.get? q) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hk : KeptAt rt S σ T pool wp tb cell sc (depth m0) (taken g) (g.regions m0) m0 σ' lines (B.proof.block 1 ++ P.block 24) st.data := h.kept
  have h1 := H.rsp
  have h2 := H.room
  have hdep := H.depth
  have e : ∀ i ≤ 48, (rspOf m0 - 48#64) + BitVec.ofNat 64 i = rspOf m0 - BitVec.ofNat 64 (48 - i) := fun i hi ↦ by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by have := H.sub (n := 48) (by omega); rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, this]; omega), show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, H.sub (by omega), H.sub (by omega)]
    omega
  have e48 : (rspOf m0 - 48#64).toNat = (rspOf m0).toNat - 48 := H.sub (n := 48) (by omega)
  have nw : NoWrap (rspOf m0 - 48#64) 56 := by unfold NoWrap; omega
  have hret : ∀ q, InRange (rspOf m0 - 48#64) 56 q → scratchRet m0 S q := fun q hq ↦ H.stkR.mpr (by have := (inRange_iff nw).mp hq; omega)
  let w : BitVec 64 := BitVec.ofNat 64 (wordOf st.data.dmem (rspOf m0) 8)
  have hw : ByteWord st.data.dmem (rspOf m0) 8 w := .ofNat ⟨fun i hi ↦ hk.stk_map H (H.stkR.mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega)), rfl⟩
  let gs := ghosts m0 [rspOf m0 - 48#64, reg m0 .rbx, reg m0 .r12, reg m0 .r13, reg m0 .r14, reg m0 .r15, reg m0 .rbp, w]
  have hrs : atRet.regions gs = frameReg m0 :: [(rspOf m0 - 48#64, 56)] := rfl
  have fb := H.base_nat
  have hwf : (atRet.envAt k gs st.data).WFRo := wf_of (fun r hr ↦ by
    rw [hrs] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨frameReg_map H hk, frameReg_wrap H⟩
    · exact ⟨fun i hi ↦ hk.stk_map H (hret _ (inRange_lt' hi)), nw⟩) (by
    rw [hrs]
    refine List.pairwise_pair.mpr (.inl ?_)
    show (frameBase m0).toNat + 3080 ≤ (rspOf m0 - 48#64).toNat
    rw [e48]
    omega)
  have sv : ∀ r ∈ rbpSlots m0, ByteWord st.data.dmem r.2 8 (reg m0 r.1) := fun r hr ↦ .of (hk.saved r hr) rfl
  refine walk_step hp wRet hpc hwf (Cut2.match_of (fun p hp' ↦ ?_) (fun w' hw' i hi ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)) ⟨trivial, trivial⟩ hr
    ⟨fun st1 hl hr1 ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hp']
    refine h.rbp.trans ?_
    show _ = (rspOf m0 - 48#64) + BitVec.ofNat 64 40
    rw [e 40 (by decide)]
  · rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    revert i
    show ByteWord st.data.dmem _ w'.n _
    simp only [atRet, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show ByteWord _ ((rspOf m0 - 48#64) + BitVec.ofNat 64 0) 8 _
      rw [e 0 (by decide)]; exact sv (.rbx, rspOf m0 - 48#64) (by simp [rbpSlots])
    · show ByteWord _ ((rspOf m0 - 48#64) + BitVec.ofNat 64 8) 8 _
      rw [e 8 (by decide)]; exact sv (.r12, rspOf m0 - 40#64) (by simp [rbpSlots])
    · show ByteWord _ ((rspOf m0 - 48#64) + BitVec.ofNat 64 16) 8 _
      rw [e 16 (by decide)]; exact sv (.r13, rspOf m0 - 32#64) (by simp [rbpSlots])
    · show ByteWord _ ((rspOf m0 - 48#64) + BitVec.ofNat 64 24) 8 _
      rw [e 24 (by decide)]; exact sv (.r14, rspOf m0 - 24#64) (by simp [rbpSlots])
    · show ByteWord _ ((rspOf m0 - 48#64) + BitVec.ofNat 64 32) 8 _
      rw [e 32 (by decide)]; exact sv (.r15, rspOf m0 - 16#64) (by simp [rbpSlots])
    · show ByteWord _ ((rspOf m0 - 48#64) + BitVec.ofNat 64 40) 8 _
      rw [e 40 (by decide)]; exact sv (.rbp, rspOf m0 - 8#64) (by simp [rbpSlots])
    · show ByteWord _ ((rspOf m0 - 48#64) + BitVec.ofNat 64 48) 8 _
      rw [e 48 (by decide), show rspOf m0 - BitVec.ofNat 64 (48 - 48) = rspOf m0 from BitVec.sub_zero _]; exact hw
  · have rg := fun {r v} (hx : wRet.S0.reg r = some v) ↦ hl.1.regs r v hx
    have hrsp : rspOf st1.data = rspOf m0 + 8 := by
      refine (rg (r := .rsp) (v := .ptr 1 56) (by decide +kernel)).trans ?_
      show (rspOf m0 - 48#64) + BitVec.ofNat 64 56 = _
      rw [show BitVec.ofNat 64 56 = 48#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
      rfl
    obtain ⟨k1, -, s1⟩ := leaf_keep H hk (env := atRet.envAt k gs st.data) rfl rfl hwf rfl hl.1 (f' := 2 ^ 64 - 8) (by
      rw [hrsp]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have : (8 : BitVec 64).toNat = 8 := rfl
      omega) (show writesWithin wRet.S0 [] = true by decide +kernel) (fun _ h ↦ by cases h)
    have same : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q ↦ hl.1.sameOutside_within hwf (show writesWithin wRet.S0 [] = true by decide +kernel) q fun ⟨_, h, _⟩ ↦ by cases h
    refine cont st1 ⟨?_, hrsp, k1.df, fun r hr ↦ ?_, ⟨lines, k1.run, k1.offLines⟩, k1.inTask, k1.hole, k1.mem, k1.kept, k1.old, k1.own⟩ same
    · refine (show st1.pc = Int64.ofBitVec w from hl.2.2).trans ((congrArg Int64.ofBitVec ?_).trans hk.ret)
      exact (ProverAsm.Bus.X64.LayoutTables.word_of_bytes fun i hi ↦ hw i hi).symm
    · have := NativeRustcX64.calleeSaved_mem hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [rg (r := .rbx) (v := .var 19) (by decide +kernel), rg (r := .rbp) (v := .var 24) (by decide +kernel), rg (r := .r12) (v := .var 20) (by decide +kernel), rg (r := .r13) (v := .var 21) (by decide +kernel),
        rg (r := .r14) (v := .var 22) (by decide +kernel), rg (r := .r15) (v := .var 23) (by decide +kernel)]

end

/-- **The whole walk of the specification** is the state after all steps. -/
theorem walk_run {g : ProductsArgs} {s : GkrState} {sp : Sponge} {bytes : List UInt8}
    (h : transcriptRun (gkrAt (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D ((g.D + 1) / 2)) g.ps.sponge = some (s, sp, bytes)) :
    transcriptRun (productsA g.D g.P) g.ps.sponge = some ((s.point, s.values), sp, bytes) := by
  have h0 : leftAt g.D ((g.D + 1) / 2) = 0 := (leftAt_eq_zero _).mpr le_rfl
  have e : productsA g.D g.P = ((gkrAt (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D ((g.D + 1) / 2)).bind fun s ↦ (gkrLayersA (layersOf g 0) (layersOf g 1) (layersOf g 2) 0 s).bind fun s ↦
      .ret (((layersOf g 2).getD g.D #[]).getD 0 0, s.point, s.values)).bind fun g ↦ .ret g.2 := by
    have := gkrA_at (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D ((g.D + 1) / 2)
    rw [h0] at this
    rw [← this]
    rfl
  rw [e, ProverAsm.Contract.Bus.transcriptRun_bind, ProverAsm.Contract.Bus.transcriptRun_bind, h, Option.bind_some]
  simp only [gkrLayersA, ProverAsm.Model.Gkr.script_ret_bind, transcriptRun, Option.map_some, Option.bind_some, List.append_nil]

/-- **The end of `prove_products_with`**: the result is written, the levels and the copies of the runs are freed, and the function returns. It is the part `Parts.done`. -/
public theorem done_part [Host] {rt : Runtime} {S Sr Sd : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {k : Nat}
    (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) (hp : Placed productsCode k) (hdrop : VecVec3DropSpecH rt Sd) (hSd : Sd + 3184 ≤ S) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) :
    Part k 1358 (Done rt S σ T pool wp tb cell sc g m0) fun st ↦
      ∃ σ' pv, ∃ z : TranscriptTier.VecHdr, ∃ point values sp bytes, Back rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) (g.regions m0) m0 σ' (pv.block 1 ++ z.block 24) st ∧
        transcriptRun (productsA g.D g.P) g.ps.sponge = some ((point, values), sp, bytes) ∧
        sp.ground = none ∧ TranscriptTier.ProverStateAt σ' st.data.dmem (reg m0 .rdx) sp (g.ps.proof ++ bytes) g.ps.openings { g.ps.heap with proof := pv } ∧
        VecEAt st.data.dmem (reg m0 .rdi) z.ptr point ∧ UsizeAt st.data.dmem (reg m0 .rdi) z.cap.toNat ∧ values.length = 3 ∧ EsAt st.data.dmem (off (reg m0 .rdi) 24) values := by
  rintro m ⟨s, sp, bytes, σ1, lines, B, P, h⟩
  have H := home_of hC (by omega)
  have hlv := ProverAsm.Transcript.X64Tier.ProverStateAt.live hC.pre.2.2.2.2.2.2.2.2.1.1
  have hpl : ∀ b ∈ psRest g, b ∈ σ.live := fun b hb ↦ hlv b (by unfold TranscriptTier.PsHeap.blocks; rw [List.append_assoc]; exact List.mem_append_right _ hb)
  have hvs := h.values.1
  refine write_drop H hp hdrop hSd hpl (List.pairwise_append.mp (apart_written hC)).1 h rfl (Reaches.refl _) fun st1 σ2 hpc1 L1 hr1 ↦ ?_
  refine free_run (t := 0) H hp hfree hSr hpl hvs L1 (i := 1378) wFree0 (by decide +kernel) (by decide +kernel) hpc1 hr1 fun st2 σ3 hpc2 L2 hr2 ↦ ?_
  refine free_run (t := 1) H hp hfree hSr hpl hvs L2 (i := 1382) wFree1 (by decide +kernel) (by decide +kernel) hpc2 hr2 fun st3 σ4 hpc3 L3 hr3 ↦ ?_
  refine free_run (t := 2) H hp hfree hSr hpl hvs L3 (i := 1387) wFree2 (by decide +kernel) (by decide +kernel) hpc3 hr3 fun st4 σ5 hpc4 L4 hr4 ↦ ?_
  refine leave H hp L4 hpc4 hr4 fun st5 hB same ↦ .done _ (.inl ?_)
  have hcap : P.cap < 2 ^ 64 := L4.point.1.cap.1
  have ec : (BitVec.ofNat 64 P.cap).toNat = P.cap := ofNat_word hcap
  have ag : ∀ a n, Ag st4.data.dmem st5.data.dmem a n := fun a n i _ ↦ same _
  have hP := L4.point.1.keep (ag _ _)
  have hT := TranscriptIn.keep L4.transcript (fun q _ ↦ same q) (ProverAsm.Transcript.X64Tier.ProverStateAt.live L4.transcript.2)
  have hbl : TranscriptTier.VecHdr.block ⟨BitVec.ofNat 64 P.cap, P.ptr⟩ 24 = P.block 24 := by
    have e0 : (BitVec.ofNat 64 P.cap = 0) ↔ P.cap = 0 := by rw [← BitVec.toNat_inj, ec]; rfl
    unfold TranscriptTier.VecHdr.block Buf.block
    simp only [ec, e0]
  exact ⟨σ5, B.proof, ⟨BitVec.ofNat 64 P.cap, P.ptr⟩, s.point, s.values, sp, bytes, hbl ▸ hB, walk_run h.state, hT.1, hT.2,
    ⟨⟨P.cap, hP.cap, hP.ptr, hP.len, hP.le, hP.small, hP.ne, hP.aligned⟩, Ag.es L4.point.2 (ag _ _)⟩, ec.symm ▸ hP.cap, hvs, Ag.es L4.values (ag _ _)⟩

#guard_axioms done_part

end ProverAsm.Bus.X64.Products.Done
