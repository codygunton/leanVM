module

public import ProverAsm.Whir.Rec.Zero.LoneLoop
public import ProverAsm.Whir.Rec.Zero.ProjectStart
import all ProverAsm.Whir.Rec.Zero.LoneWalks
import ProverAsm.Whir.Rec.Commit.Sum58
import ProverAsm.Whir.Open.Free
import ProverAsm.Whir.Open.Calls.Bytes
import ProverAsm.Whir.Rec.Rounds.State
import ProverAsm.Whir.Rec.Commit.Steps
import ProverAsm.Runtime.X64.Hrk.Kit
import ProverAsm.Heavy

/-!
# The projection, from its closure to its rows (x86-64)

- `ProjEnv`: what the projection needs besides the cut: the code of its functions, the library's contracts, the stack.
- `ZeroBase.move`: what the cuts of level `0` share, after a step. `projSite`: the read-only data of the dispatch.
- `proj_tail`: the job's end (406 to 411). `to_projected`: **from `AtProject` (250) to `AtProjected` (411)**, by the pool or by the code's own loop, or to a refused allocation of the projection's closure.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.Open (itAt Lead FrLow SiteRo Bd BdStay Seen Clr clr_ne clr_get ghosts frameReg bd_walk own_live own_eq own_nodup one_eq)
open ProverAsm.Whir.Rec.Commit (nat64)
open ProverAsm.Model.Transcript (ProverState)
open ProverX64V3Clmul.Whir.Project
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The surroundings of the projection**: the call's entry, the code of its functions, the library's contracts, `Sd` bytes of stack for a claim. -/
structure ProjEnv [Host] (rt : Runtime) (S Sd : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (W : Array E) (m0 : MachineData) (k kt kp kf kd ka : Nat) : Prop where
  pre : RecEntry rt S σ T pool wp tb cell sc a W m0
  img : RecImage S σ T pool wp tb cell sc a m0
  tbs : sc.tbs 0 = tb
  shape : RecShape a
  placed : Placed recCode k
  tramp : Placed ProverX64V3Clmul.Whir.BasisTermsClosure0.code kt
  proj : ProjPlaced kp kf kd ka
  lib : LoneLib rt tb
  hole : HoleOff rt
  drain : DrainSpecMachine rt Sd cell sc.off
  stack : Sd + drainFrame + 8 + recFrame ≤ S
  room : frames + rt.budget ≤ Sd

/-- The ranges of the frame that the job's way writes: on the pool, and by the code's own loop. -/
def wroteP : List (Nat × Nat) := [(128, 132), (2176, 2200)]

/-- The ranges that the code writes from 250 to 411. -/
def wrote411 : List (Nat × Nat) := [(8, 16), (40, 48), (128, 132), (160, 168), (224, 232), (680, 688), (928, 936), (2176, 2200)]

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 m m' : MachineData} {pb : PsBufs} {sp : Sponge}
  {lines' lines'' : Nat → BitVec 64 × Nat} {X X' : List (BitVec 64 × Nat)} {ps : ProverState} {L : List (Nat × Nat)}

/-- **What the cuts share, after a step** that leaves the `ProverState`. -/
theorem ZeroBase.move (h : ZeroBase rt S σ T pool wp tb cell sc a m0 σ' lines' pb sp X ps m)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ'' lines'' (X' ++ (stayBlocks a m0.dmem ++ pb.blocks)) m') (hs : BdStay m0 recFrame a.ps L (stayBlocks a m0.dmem ++ pb.blocks) m.dmem m'.dmem)
    (hL : ([72, 216, 368, 536, 544, 736, 2064, 2072, 2080, 2648, 7824].all fun o ↦ clear L o) = true) : ZeroBase rt S σ T pool wp tb cell sc a m0 σ'' lines'' pb sp X' ps m' := by
  simp only [List.all_eq_true] at hL
  have hfr : recFrame = 7816 := rfl
  refine ⟨hk, h.same.trans (hs.own.sub fun _ hb ↦ List.mem_append_left _ hb), fun w hw ↦ hs.frame.frWord (h.words w hw) (hL _ ?_) ?_, hs.frame.frWord h.tag (hL _ (by simp)) (by omega), h.holds,
    Eqs.proverState (own := stayBlocks a m0.dmem ++ pb.blocks) (fun i hi ↦ hs.state _ (inRange_lt' hi)) hs.own (fun _ hb ↦ List.mem_append_right _ hb) h.state⟩
  · simp only [zeroWords1, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [zeroWords1, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega

/-- The sizes of the projection after a step. -/
theorem ProjectWords.move (h : ProjectWords a m0 m) (hf : FrSame m0 recFrame (recFrame + 8 + 8) L m.dmem m'.dmem)
    (hL : (([16, 48, 88, 96, 184, 208, 280, 376, 560].all fun o ↦ clear L o) && clear L 3136 136) = true) : ProjectWords a m0 m' := by
  simp only [Bool.and_eq_true, List.all_eq_true] at hL
  have hfr : recFrame = 7816 := rfl
  refine ⟨fun i hi ↦ (hf.fr hL.2 (by omega) i hi).trans (h.terms i hi), fun w hw ↦ hf.frWord (h.words w hw) (hL.1 _ ?_) ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega

theorem proj_vt : (projectVtableLabel, projectLabel) ∈ whirVtables := List.mem_of_getElem? (i := 3) rfl

theorem proj_vt_mem : (addrOf projectVtableLabel, vtableCall + 8) ∈ vtableRegions (dispatchVtables (whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables)) :=
  List.mem_map.mpr ⟨(projectVtableLabel, vtableCall + 8), List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ proj_vt)), rfl⟩, rfl⟩

/-- **The read-only data of the dispatch and `IN_TASK`**, from the entry. -/
theorem projSite (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) :
    SiteRo S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 site54.vt (Kraken.label! projectLabel) := by
  have hm := proj_vt
  have hvt : site54.vt = projectVtableLabel := rfl
  rw [hvt]
  have hc := hE.pre.2.2.2.2.1
  have hv : VtableSlotAt m0.dmem (addrOf projectVtableLabel) vtableCall (Kraken.label! projectLabel) := hc.2.2.2.2.2.2.1 (projectVtableLabel, projectLabel) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)))
  have hsub : ∀ r ∈ [(addrOf projectVtableLabel, vtableCall + 8)], r ∈ readOnly := fun r hr ↦ by
    rw [List.mem_singleton.mp hr]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ proj_vt_mem))
  exact ⟨hI.inTaskOff, hI.inTaskGot, hI.inTaskRo, (ro_of hE hI).sub hsub, hv, hc.1.1.1⟩

end

theorem split_own {α : Type} {b : α} {A B C own : List α} (h : own = [b] ++ A ++ (B ++ C)) (hn : own.Nodup) : b ∈ own ∧ (∀ x ∈ B, x ∈ own) ∧ b ∉ B ∧ ∀ x ∈ A ++ (B ++ C), x ∈ own ∧ x ≠ b := by
  rw [List.append_assoc] at h
  subst h
  have h3 := (List.nodup_append.mp hn).2.2 b (List.mem_singleton_self b)
  exact ⟨List.mem_append_left _ (List.mem_singleton_self b), fun x hx ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx)), fun hb ↦ h3 b (List.mem_append_right _ (List.mem_append_left _ hb)) rfl,
    fun x hx ↦ ⟨List.mem_append_right _ hx, fun e ↦ h3 x hx e.symm⟩⟩

theorem perm_own {α : Type} {b : α} {P P' A C own : List α} (h : P'.Perm P) (ho : own = [b] ++ A ++ C) : ((P ++ b :: A) ++ C).Perm (P' ++ own) := by
  rw [ho, List.append_assoc]
  exact h.symm.append (.refl _)

theorem blocks_range (y : Lay) (pn : Nat → BitVec 64) (n : Nat) : (y.blocks pn 0 n).Perm ((List.range n).map fun t ↦ (pn t, 24 * y.nT)) := by
  rw [List.range_eq_range']
  exact blocks_perm y pn 0 n

/-- **The number of the tasks.** -/
theorem tasks_num' {a : RecArgs} (hN : Nums a) (T : Nat) : 0 < partsA T a ∧ 0 < a.nLanes * partsA T a ∧ a.nLanes * partsA T a < 2 ^ 22 := by
  have hb := blocks_eq hN
  have hB : 0 < a.B.terms.nBlocks := Nat.two_pow_pos _
  have hp := per_ok T a.nLanes hB
  have h1 := (cuts_of hB hp.1 rfl).1
  have h2 : partsA T a ≤ a.B.terms.nBlocks := by
    refine Nat.div_le_of_le_mul ?_
    obtain ⟨q, hq⟩ : ∃ q, perA T a = q + 1 := ⟨perA T a - 1, by have : 0 < perA T a := hp.1; omega⟩
    rw [hq, Nat.add_mul, Nat.one_mul]
    have := Nat.mul_le_mul_left q hB
    omega
  have h3 : a.B.terms.nBlocks ≤ 2 ^ 15 := by
    rw [hb]
    exact Nat.pow_le_pow_right (by decide) (by have := hN.mu; omega)
  refine ⟨h1, Nat.mul_pos (by have := hN.lanes; omega) h1, ?_⟩
  calc a.nLanes * partsA T a ≤ 64 * 2 ^ 15 := Nat.mul_le_mul (by have := hN.lanes; omega) (by omega)
    _ < 2 ^ 22 := by decide

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 : MachineData} {pb : PsBufs} {sp : Sponge}
  {lines' : Nat → BitVec 64 × Nat} {k kt kp kf kd ka : Nat} {s0 st : MachineState} {R : MachineState → Prop}

theorem ProjEnv.lone (E : ProjEnv rt S Sd σ T pool wp tb cell sc a W m0 k kt kp kf kd ka) {buf : BitVec 64} {own : List (BitVec 64 × Nat)} {d1 : MachineData} (hM : ProjMem a m0 T buf d1)
    (h1 : ∀ b ∈ stayBlocks a m0.dmem, b ∈ own) (h2 : (buf, 24 * (a.nLanes * partsA T a)) ∈ own) (h3 : (buf, 24 * (a.nLanes * partsA T a)) ∉ stayBlocks a m0.dmem) :
    LoneEnv rt S Sd σ T pool wp tb cell sc a W m0 buf own d1 k kp kf kd ka site54.vt (Kraken.label! projectLabel) where
  pre := E.pre
  img := E.img
  tbs := E.tbs
  shape := E.shape
  placed := E.placed
  proj := E.proj
  lib := E.lib
  hole := E.hole
  ro := projSite E.pre E.img
  stack := by have := E.stack; omega
  budget := by have := E.room; unfold frames at this; omega
  mem := hM
  keep := h1
  out := h2
  apart := h3
  small := Nat.lt_trans (tasks_num' (nums E.pre E.shape) T).2.2 (by decide)

/-- **The job's end** (406 to 411), by either way: the length of `P` is made, `IN_TASK` is cleared. -/
theorem job_end {own : List (BitVec 64 × Nat)} (E : ProjEnv rt S Sd σ T pool wp tb cell sc a W m0 k kt kp kf kd ka)
    (bd : Bd rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 recFrame σ' lines' own st.data) (w8 : FrWord m0 8 (itAt tb).toNat st.data) (w464 : FrWord m0 464 a.nLanes st.data) (w376 : FrWord m0 376 a.nTerms st.data)
    (hpc : st.pc = Host.addrOf (k + 406)) (hr : Reaches s0 st)
    (cont : ∀ st', CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st'.data → BdStay m0 recFrame a.ps [] own st.data.dmem st'.data.dmem → reg st'.data .r13 = reg st.data .r13 →
      reg st'.data .r12 = BitVec.ofNat 64 (a.nLanes * a.nTerms) → st'.pc = Host.addrOf (k + 411) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of E.pre E.img E.tbs
  have hAr := args_of E.pre E.img
  have hS : recFrame + 8 ≤ S := by have := E.stack; omega
  let g := ghosts m0 recFrame [BitVec.ofNat 64 a.nLanes, BitVec.ofNat 64 a.nTerms, itAt tb, reg st.data .r13]
  have h0 : (atLy.regions g)[0]? = some (frameReg m0 recFrame 8) := rfl
  have h1 : (atLy.regions g)[1]? = some (itAt tb, 1) := rfl
  have P := fun o ↦ fr_ptr (k := k) (d := st.data) h0 o
  have seen : Seen S m0 8 st.data.dmem (itAt tb, 1) := by
    refine ⟨Nat.succ_pos 0, by unfold NoWrap; have := (itAt tb).isLt; show (itAt tb).toNat + 1 ≤ _; omega, fun i hi ↦ ?_, fun q hq ↦ by rw [one_eq hq]; exact H.taskOff.1, fun i hi hq ↦ hAr.task i hi (one_eq hq)⟩
    obtain rfl : i = 0 := by have : i < 1 := hi; omega
    rw [show itAt tb + BitVec.ofNat 64 0 = itAt tb from BitVec.add_zero _]
    exact bd.map
  refine bd_walk (rs := [(itAt tb, 1)]) (g := g) H hS hAr E.placed bd (by decide) [] (fun _ hx ↦ absurd hx List.not_mem_nil) wLy (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) rfl
    (fun r hr ↦ List.mem_singleton.mp hr ▸ seen) (List.pairwise_singleton _ _) hpc ?_ ?_ (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) ⟨trivial, trivial⟩ hr ⟨fun c hl hr' K ↦ ?_, trivial⟩
  · intro p hp
    simp only [atLy, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (show rspOf st.data = _ from bd.kept.rsp).trans ((show fr m0 0 = _ by unfold fr; simp).symm.trans (P 0).symm)
    · rfl
  · have w : ∀ {o v : Nat} {s : Sym}, FrWord m0 o v st.data → (s.eval (atLy.envAt k g st.data)).toNat = v → WordAt st.data.dmem ((atLy.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + 8)) 8 (s.eval (atLy.envAt k g st.data)).toNat := fun hw e ↦ by
      rw [e]; exact ProverAsm.Whir.Open.fr_word (n := 8) hw
    intro p hp
    simp only [atLy, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact w w464 (nat64 (w464.2 ▸ ProverAsm.Whir.Rec.Commit.wordOf_lt _ _))
    · exact w w376 (nat64 (w376.2 ▸ ProverAsm.Whir.Rec.Commit.wordOf_lt _ _))
    · refine w w8 (congrArg BitVec.toNat ?_)
      show itAt tb + BitVec.ofInt 64 0 = itAt tb
      exact BitVec.add_zero _
  · obtain ⟨b1, b2, -⟩ := K (o := 8) (f' := recFrame) [(1, 0, 1)] rfl (by omega) (by decide +kernel) fun p hp ↦ .inr (by
      rw [List.mem_singleton.mp hp]
      refine ⟨by decide, fun b n hb ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h1.symm.trans hb))
      exact ⟨Nat.le_refl _, .inl ⟨rfl, rfl⟩⟩)
    have hz : c.data.dmem.get? (itAt tb) = some 0 := by
      have h := hl.1.mem 1 _ 1 h1 0 (by decide)
      rw [show itAt tb + BitVec.ofNat 64 0 = itAt tb from BitVec.add_zero _] at h
      rw [h]
      unfold memByte
      rw [show findWrite 1 0 wLy.S0.mem = some (.lit 0, 0) by decide +kernel]
      show some (Sym.byteOf (BitVec.ofNat 64 0) 0) = some 0
      decide
    refine cont c (b1.out H hS (by decide) hz) (b2.weaken (fun b hb ↦ List.mem_filter.mpr ⟨hb, by simp⟩) (by decide)) (hl.1.regs .r13 _ rfl) ((hl.1.regs .r12 _ rfl).trans ?_) hl.2.2 hr'
    exact mul_nat a.nLanes a.nTerms

/-- **From `AtProject` to `AtProjected`.** -/
theorem to_projected (E : ProjEnv rt S Sd σ T pool wp tb cell sc a W m0 k kt kp kf kd ka) (h : AtProject rt S σ T pool wp tb cell sc a m0 σ' lines' pb sp T st.data) (hpc : st.pc = Host.addrOf (k + 250)) (hr : Reaches s0 st)
    (stop : ∀ e, ClaimNull (projCalls kp) e → Reaches s0 e → R e)
    (cont : ∀ st' pn σ2 l2, AtProjected rt S σ T pool wp tb cell sc a m0 σ2 l2 pb sp T pn (reg st.data .rbx) st'.data → st'.pc = Host.addrOf (k + 411) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of E.pre E.img E.tbs
  have hAr := args_of E.pre E.img
  have hN := nums E.pre E.shape
  have hS : recFrame + 8 ≤ S := by have := E.stack; omega
  have hro := E.room
  have hsk := E.stack
  have hdr : drainFrame = 128 := rfl
  have hfrm : frames = 13968 := rfl
  have hfr : recFrame = 7816 := rfl
  obtain ⟨n1, n2, n3⟩ := tasks_num' hN T
  have r13 : reg st.data .r13 = BitVec.ofNat 64 (a.nLanes * partsA T a) := h.tasks
  have r13n : (reg st.data .r13).toNat = a.nLanes * partsA T a := by rw [r13, nat64 (by omega)]
  have Ro := projSite E.pre E.img
  obtain ⟨buf, hbuf⟩ : ∃ buf, reg st.data .rbx = buf := ⟨_, rfl⟩
  -- The held blocks: the output first.
  have hblk : blkAt st.data.dmem (fr m0 960) 24 = [(buf, 24 * (a.nLanes * partsA T a))] := by
    have c1 : wordOf st.data.dmem (fr m0 960) 8 = a.nLanes * partsA T a := h.cap.2.trans r13n
    have c2 : wordOf st.data.dmem (off (fr m0 960) 8) 8 = buf.toNat := by
      have := h.rbx.1.2
      rw [hbuf] at this
      rw [← fr_off]; exact this
    unfold blkAt
    rw [c1, c2, ite_eq_right (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hbase := h.base
  rw [hblk] at hbase
  obtain ⟨own, hown⟩ : ∃ own, own = [(buf, 24 * (a.nLanes * partsA T a))] ++ blkAt m0.dmem a.basis 24 ++ (stayBlocks a m0.dmem ++ pb.blocks) := ⟨_, rfl⟩
  have hk := hbase.kept
  rw [← hown] at hk
  have hnd := own_nodup hk
  obtain ⟨i1, i2, i3, rest0⟩ := split_own hown hnd
  have rest : ∀ b ∈ blkAt m0.dmem a.basis 24 ++ (stayBlocks a m0.dmem ++ pb.blocks), b ∈ noBuf own (buf, 24 * (a.nLanes * partsA T a)) := fun b hb ↦ List.mem_filter.mpr ⟨(rest0 b hb).1, decide_eq_true (rest0 b hb).2⟩
  have hnb : ∀ b ∈ noBuf own (buf, 24 * (a.nLanes * partsA T a)), b ∈ own ∧ b ≠ (buf, 24 * (a.nLanes * partsA T a)) := fun b hb ↦ ⟨(List.mem_filter.mp hb).1, of_decide_eq_true (List.mem_filter.mp hb).2⟩
  have bd0 := ProverAsm.Whir.Open.bd_of H hS (by decide) hk
  have mem0 : ProjMem a m0 T buf st.data := by
    refine ⟨fun w hw ↦ ?_, h.closure, ⟨by rw [← hbuf]; exact h.chain.1, h.chain.2⟩, h.sizes.terms, hbase.same, fun q hq ↦ bd_ro E.pre E.img E.tbs bd0 hq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h.nums.2.2.1, h.nums.2.2.2.2, h.nums.1, h.nums.2.2.2.1, h.nums.2.1, h.sizes.words (376, a.nTerms) (by simp)]
  refine project_start E.pre E.img E.tbs E.placed E.lib.tls E.lib.plt (Sr := rt.budget) (by omega) (fun hx ↦ Ro.off H (.inl (.inr (.inl hx)))) hk r13 (by omega) hpc hr fun s1 st1 σ1 M L hf q13 w8 wU hw hr1 ↦ ?_
  have lowS : ∀ {q}, FrLow m0 recFrame q → scratchRet m0 S q := fun hq ↦ H.stkR.mpr (by have := H.rsp; unfold FrLow at hq; omega)
  have S1 : BdStay m0 recFrame a.ps [(8, 16), (40, 48), (160, 168), (224, 232), (680, 688), (928, 936)] own st.data.dmem st1.data.dmem := by
    refine ⟨(M.frame.trans hf).mono (by decide), M.same.trans fun b hb q hq ↦ L.same q fun hx ↦ ?_, fun q hq ↦ (L.same q fun hx ↦ ?_).trans (M.state q hq)⟩
    · exact hx.elim (fun hx ↦ M.kept.own_stk H hb hq (lowS hx)) fun hx ↦ M.kept.own_task H hb (by rw [hx] at hq; exact hq)
    · exact hx.elim (fun hx ↦ H.stk_blocks (lowS hx) ⟨_, List.mem_cons_self, hq⟩) fun hx ↦ H.task_blocks ⟨_, List.mem_cons_self, by rw [hx] at hq; exact hq⟩
  have bd1 : Bd rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 recFrame σ1 lines' own st1.data := by
    have hm : (st1.data.dmem.get? (itAt tb)).isSome := L.kept _ (by rw [ProverAsm.Whir.Open.task_zero M.kept.inTask]; rfl)
    refine ⟨M.kept.walk H (by omega) (L.rsp.trans M.kept.rsp) (L.df.trans M.kept.df.symm) (fun q hq ↦ ?_) (W := FrLow m0 recFrame) (fun q hq ↦ ?_) fun q hq ↦ hq.mine H (by omega) (by omega), hm⟩
    · rw [clr_get]
      split
      · rfl
      · exact L.kept q hq
    · by_cases e : q = itAt tb
      · rw [e, clr_get, ite_eq_left rfl, ProverAsm.Whir.Open.task_zero M.kept.inTask]
      · rw [clr_ne e]
        exact L.same q fun hx ↦ hx.elim hq e
  have mem1 := mem0.stay E.pre E.img E.tbs S1 (by decide) i2 bd1
  -- From the job's end on, by either way.
  have fin : ∀ {e : MachineState} {pn : Nat → BitVec 64} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}, TasksAt rt S σ T pool wp tb cell sc a m0 buf own st1.data.dmem pn (a.nLanes * partsA T a) σ2 l2 wroteP e.data → e.pc = Host.addrOf (k + 406) →
      Reaches s0 e → Eventually (step1 Host.exe) R e := by
    intro e pn σ2 l2 D pe re
    have S2 : BdStay m0 recFrame a.ps wrote411 (noBuf own (buf, 24 * (a.nLanes * partsA T a))) st.data.dmem e.data.dmem := ((S1.weaken (fun b hb ↦ (hnb b hb).1) (L' := wrote411) (by decide)).trans D.stay).weaken (fun _ h ↦ h) (by decide)
    have w1 : ∀ {o v}, FrWord m0 o v st1.data → clear wroteP o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v e.data := fun hw hc ho ↦ D.stay.frame.frWord hw hc ho
    have w0 : ∀ {o v}, FrWord m0 o v st.data → clear wrote411 o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v e.data := fun hw hc ho ↦ S2.frame.frWord hw hc ho
    refine job_end E D.bd (w1 w8 (by decide) (by omega)) (w0 h.lanes (by decide) (by omega)) (w0 (h.sizes.words (376, a.nTerms) (by simp)) (by decide) (by omega)) pe re fun f K2 s2 f13 f12 pf rf ↦ ?_
    have S3 : BdStay m0 recFrame a.ps wrote411 (noBuf own (buf, 24 * (a.nLanes * partsA T a))) st.data.dmem f.data.dmem := (S2.trans (s2.weaken (L' := []) (fun b hb ↦ List.mem_append_right _ (hnb b hb).1) (by decide))).weaken (fun _ h ↦ h) (by decide)
    have v1 : ∀ {o v}, FrWord m0 o v st1.data → clear wroteP o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v f.data := fun hw hc ho ↦ s2.frame.frWord (w1 hw hc ho) rfl ho
    have v0 : ∀ {o v}, FrWord m0 o v st.data → clear wrote411 o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v f.data := fun hw hc ho ↦ S3.frame.frWord hw hc ho
    have perm : (((List.range (a.nLanes * partsA T a)).map (fun t ↦ (pn t, 24 * a.nTerms)) ++ ((buf, 24 * (a.nLanes * partsA T a)) :: blkAt m0.dmem a.basis 24)) ++ (stayBlocks a m0.dmem ++ pb.blocks)).Perm
        ((projLay a m0 T buf).blocks pn 0 (a.nLanes * partsA T a) ++ own) :=
      perm_own (blocks_range (projLay a m0 T buf) pn (a.nLanes * partsA T a)) hown
    have r13f : reg f.data .r13 = BitVec.ofNat 64 (a.nLanes * partsA T a) := f13.trans D.r13
    have r13fn : (reg f.data .r13).toNat = a.nLanes * partsA T a := by rw [r13f, nat64 (by omega)]
    have hst : ∀ b ∈ stayBlocks a m0.dmem ++ pb.blocks, b ∈ noBuf own (buf, 24 * (a.nLanes * partsA T a)) := fun b hb ↦ rest b (List.mem_append_right _ hb)
    rw [hbuf] at cont
    have hlev := hN.levels
    have hlog : (a.levels.map (·.logInvRate)).headD 0 + a.μ - (a.levels.map (·.fold)).headD 0 < 2 ^ 64 := by
      obtain ⟨q, rs, hh⟩ := hN.head
      rw [hh]
      simp only [List.map_cons, List.headD_cons]
      have := hN.rate; have := hN.mu
      omega
    have hln := hN.lanes
    refine cont f pn σ2 l2 ⟨?_, fun w hw ↦ ?_, h.sameA.trans (S3.own.sub fun b hb ↦ rest b (List.mem_append_left _ hb)), h.sizes.move S3.frame (by decide), r13f, f12, v0 h.lanes (by decide) (by omega), v0 h.nums.2.2.1 (by decide) (by omega),
      ⟨?_, ?_, ?_⟩, fun t ht ↦ ?_⟩ pf rf
    · exact hbase.move (ProverAsm.Whir.Rec.Rounds.kept_sub K2 (fun b hb ↦ perm.mem_iff.mp hb) (perm.nodup_iff.mpr (own_nodup K2))) (S3.weaken hst (L' := wrote411) (by decide)) (by decide)
    · simp only [zeroWords2, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact v1 w8 (show clear wroteP 8 = true by decide) (by simp only; omega)
      · have := wU (160, .r12) (by simp [wantU])
        rw [h.r12, nat64 (by omega)] at this
        exact v1 this (show clear wroteP 160 = true by decide) (by simp only; omega)
      · have := wU (680, .rbp) (by simp [wantU])
        rw [h.rbp, nat64 hlog] at this
        exact v1 this (show clear wroteP 680 = true by decide) (by simp only; omega)
      · have := wU (928, .r14) (by simp [wantU])
        rw [h.r14, nat64 (by omega)] at this
        exact v1 this (show clear wroteP 928 = true by decide) (by simp only; omega)
    · have := wU (224, .rbx) (by simp [wantU])
      rw [hbuf] at this
      exact v1 this (by decide) (by omega)
    · have := wU (40, .r15) (by simp [wantU])
      rw [h.r15, r13n] at this
      rw [r13fn]
      exact v1 this (by decide) (by omega)
    · have := h.bytes
      rw [r13n] at this
      rw [r13fn]
      exact v0 this (by decide) (by omega)
    · rw [r13fn] at ht
      have hnw := (own_live D.bd.kept (List.mem_append_right _ i1)).2.1
      refine rowAt_keep (D.rows t ht) (fun q hq ↦ s2.own _ (List.mem_append_right _ i1) q (range_part (o := 24 * t) (k := 24) (by omega) hq)) fun q hq ↦ ?_
      refine s2.own (pn t, 24 * (projLay a m0 T buf).nT) (List.mem_append_left _ ((blocks_perm _ pn 0 _).mem_iff.mpr (List.mem_map.mpr ⟨t, List.mem_range'_1.mpr (by omega), rfl⟩))) q ?_
      have hq : InRange (pn t) (24 * ((projLay a m0 T buf).row t).size) q := hq
      rwa [show ((projLay a m0 T buf).row t).size = (projLay a m0 T buf).nT from row_size _ _ _ _ _] at hq
  rcases hw with ⟨pc1, hT2, -⟩ | pc1
  · -- The pool's way.
    obtain ⟨hin, hby⟩ := proj_in hS E.pre E.img E.tbs E.shape mem1 M.kept i1 i2 i3 E.tramp hro
    have q13n : (reg st1.data .r13).toNat = a.nLanes * partsA T a := by rw [q13, nat64 (by omega)]
    have B := project_body (sc := sc) (T := T) (cell := cell) ProverX64V3Clmul.Whir.Project.Body.projectClaims E.tramp E.proj.pc E.proj.pf E.proj.pd E.proj.pa hin rfl q13n.symm (show a.nLanes * partsA T a < 2 ^ 58 by omega) hby fun q hq ↦ ⟨_, i1, hq⟩
    refine (eventually_reaches (project_pool H M.kept hAr E.placed Ro (ro_of E.pre E.img) L E.stack hT2 (by omega) E.drain E.hole B pc1)).bind fun e ⟨hx, hr2⟩ ↦ ?_
    rcases hx with hx | ⟨pe, e13, D, σ2, l2, hK⟩
    · exact .done _ (stop e hx (hr1.trans hr2))
    obtain ⟨pn, K, rw'⟩ := hK (Clr tb e.data) rfl D.df (fun q hq ↦ by
      rw [clr_get]
      split
      · rfl
      · exact hq) (fun q hq ↦ clr_ne hq) (by rw [clr_get, ite_eq_left rfl])
    have p1 := (blocks_perm (projLay a m0 T buf) pn 0 (a.nLanes * partsA T a)).append_right own
    have K' := ProverAsm.Whir.Rec.Rounds.kept_sub K (fun b hb ↦ p1.mem_iff.mp hb) (p1.nodup_iff.mpr (own_nodup K))
    have hnw := (own_live M.kept i1).2.1
    refine fin ⟨⟨K', D.map _ bd1.map H.task_rt fun ⟨r, hr, hq⟩ ↦ H.task_blocks ⟨r, List.mem_cons_of_mem _ hr, hq⟩⟩, ⟨D.frame.mono (by decide), fun b hb q hq ↦ D.held q ⟨b, (hnb b hb).1, hq⟩ fun hx ↦ (hnb b hb).2 (own_eq M.kept (hnb b hb).1 i1 hq hx), D.state⟩, fun t ht ↦ ?_,
      e13.trans q13⟩ pe (hr1.trans hr2)
    refine rowAt_keep (rw' t ht) (fun q hq ↦ (clr_ne fun e ↦ ?_).symm) fun q hq ↦ (clr_ne fun e ↦ ?_).symm
    · rw [e] at hq
      exact M.kept.own_task H i1 (range_part (o := 24 * t) (k := 24) (by omega) hq)
    · rw [e] at hq
      refine K.own_task H (b := (pn t, 24 * (projLay a m0 T buf).nT)) (List.mem_append_left _ (List.mem_map.mpr ⟨t, List.mem_range'_1.mpr ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact ht⟩, rfl⟩)) ?_
      rwa [show ((projLay a m0 T buf).row t).size = (projLay a m0 T buf).nT from row_size _ _ _ _ _] at hq
  · -- The code's own loop.
    refine lone_tasks (E.lone mem1 i2 i1 i3) n2 bd1 q13 pc1 hr1 stop fun e pn σ2 D pe re ↦ ?_
    exact fin ⟨D.bd, D.stay.weaken (fun _ h ↦ h) (by decide), D.rows, D.r13⟩ pe re

end

#guard_axioms job_end
#guard_axioms to_projected

end

end ProverAsm.Whir.Rec.Zero
