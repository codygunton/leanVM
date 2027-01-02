module

public import ProverAsm.Whir.Rec.Commit.Walk0
public import ProverAsm.Whir.Rec.Commit.New
public import ProverAsm.Commit.X64.Keep.Finish
public import ProverAsm.Commit.X64.Keep.JInst
import all ProverAsm.Whir.Rec.Commit.Walks3
import ProverAsm.Heavy

/-!
# A level's next commitment: the tree

- `root_copy` (2780 to 2789): the codeword's tag is stored and the builder moved to `3136(%rsp)`.
- `root_finish` (2789 to 2792): the tree is at `288(%rsp)`; the builder's blocks are freed or taken.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Finish (FlagsSet)
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)
open ProverAsm.Statement.TranscriptTier (LiveSwap)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

def gJ (m0 m : MachineData) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | 18 => reg m .rax
  | _ => 0

def limJ : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 440, 448), (0, 408, 416), (0, 968, 976)]

end

public section

theorem finish_callee : finishLabel ∈ recCallees := callee_mem 2791 (by decide +kernel) (by decide +kernel)

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {own own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState}

/-- **From 2780 to 2789.** -/
theorem root_copy (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hp : Placed recCode k) (hspec : MemcpySpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) (hpc : st.pc = Host.addrOf (k + 2780)) (hr : Reaches s0 st) {tg : Nat} (hax : (reg st.data .rax).toNat = tg)
    (r12 : reg st.data .r12 = (Kraken.label! "memcpy").toBitVec) (r14 : reg st.data .r14 = fr m0 288) (r15 : reg st.data .r15 = fr m0 3136) {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc blocks ps m0 st.data.dmem own recFrame σ' lines' own (frOf limJ ++ [(3136, 3464)]) st'.data → st'.pc = Host.addrOf (k + 2789) →
      reg st'.data .r14 = fr m0 288 → reg st'.data .r15 = fr m0 3136 → FrWord m0 960 tg st'.data → FrWord m0 400 2 st'.data → FrWord m0 432 0 st'.data →
      (∀ i < 328, st'.data.dmem.get? (fr m0 3136 + BitVec.ofNat 64 i) = st.data.dmem.get? (fr m0 1168 + BitVec.ofNat 64 i)) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hS : recFrame + 8 ≤ S := by omega
  refine walk0 (g := gJ m0 st.data) H hAr hS hp hk wJ rfl rfl rfl rfl rfl rfl hpc ?_ ?_ ⟨rfl, trivial⟩ hr ⟨fun st1 hl hr1 ↦ ?_, trivial⟩
  · intro p hp'
    simp only [atJ, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rfl)
    · exact .inr (.inr r12)
    · exact .inr (.inl ⟨288, rfl, r14⟩)
    · exact .inr (.inl ⟨3136, rfl, r15⟩)
  · exact fun w hw ↦ absurd hw List.not_mem_nil
  obtain ⟨hM1, frw, rg, rp⟩ := leaf0 H hAr hS hk rfl rfl hl (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := limJ) (by decide +kernel) (by decide)
  have hpc1 : st1.pc = Kraken.label! "memcpy" ∧ retOf st1.data = Host.addrOf (k + 2789) := hl.2.2
  obtain ⟨f1, f2, -⟩ := frame_lent H hM1.kept hSr (o := 1168) (n := 328) (by decide)
  have n1 := frame_nat H hM1.kept hS (o := 1168) (by decide)
  have n2 := frame_nat H hM1.kept hS (o := 3136) (by decide)
  refine copy_step H hAr hspec hSr (Mid.start hM1.kept) hpc1.1 hr1 (o := 3136) (n := 328) (p := fr m0 1168) (by decide) (rp .rdi rfl) (rp .rsi rfl) (by rw [rg .rdx rfl]; rfl) f2 f1 (by unfold Apart; omega)
    fun st2 hM2 hpc2 hsv hb hr2 ↦ ?_
  have w960 : FrWord m0 960 tg st1.data := by
    have := frw (o := 960) (v := .var 18) (by decide +kernel)
    rwa [show ((Sym.var 18).eval (atJ.envAt k (gJ m0 st.data) st.data)).toNat = tg from hax] at this
  refine cont st2 (by simpa only [List.nil_append] using hM1.trans hM2) (hpc2.trans hpc1.2) ((hsv _ rfl).trans (rp .r14 rfl)) ((hsv _ rfl).trans (rp .r15 rfl)) (hM2.word w960 (by decide) (by decide))
    (hM2.word (frw (o := 400) (v := .lit 2) (by decide +kernel)) (by decide) (by decide)) (hM2.word (frw (o := 432) (v := .lit 0) (by decide +kernel)) (by decide) (by decide)) (fun i hi ↦ ?_) hr2
  rw [hb i hi]
  exact (hM1.frame.fr (o := 1168) (n := 328) (by decide) (by decide)) i hi

/-- **From 2789 to 2792: `finish`.** `keep`: the held blocks that are not the builder's. -/
theorem root_finish (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hp : Placed recCode k) {lanes : Nat}
    (hspec : ∀ σ st np up ups fp, SpecOrAbort (Kraken.label! finishLabel) (fun m ↦ FinishPre rt Sr lanes σ st np up ups fp m ∧ FlagsSet m.dmem fp) fun m m' ↦ FinishPostCap rt Sr σ st np up ups fp m m' ∧ m'.df = false)
    (hSr : Sr + (recFrame + 8) ≤ S) (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) (hpc : st.pc = Host.addrOf (k + 2789)) (hr : Reaches s0 st)
    (r14 : reg st.data .r14 = fr m0 288) (r15 : reg st.data .r15 = fr m0 3136) {B : Builder} {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
    (hB : BuilderAt st.data.dmem (fr m0 3136) lanes B np up ups fp) (hfa : FlagsAt st.data.dmem B fp done) (hfs : FlagsSet st.data.dmem fp) (hpos : ∀ r ∈ (builderRegions (fr m0 3136) np up ups fp B).tail, 0 < r.2)
    (hown : ∀ r ∈ (builderRegions (fr m0 3136) np up ups fp B).tail, r ∈ own) (hap : (builderRegions (fr m0 3136) np up ups fp B).tail.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)
    {keep : List (BitVec 64 × Nat)} (hkeep : ∀ b ∈ keep, b ∈ own ∧ b ∉ (builderRegions (fr m0 3136) np up ups fp B).tail) (hnd : keep.Nodup) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' t nodes cap, Mid rt S σ T pool wp tb cell sc blocks ps m0 st.data.dmem keep recFrame σ'' lines' ((nodes, 32 * cap) :: keep) (frOf [(0, 0, 8)] ++ [(288, 328)]) st'.data → st'.pc = Host.addrOf (k + 2792) →
      reg st'.data .r15 = fr m0 3136 → B.finish = some t → CutTreeModelAt st'.data.dmem (fr m0 288) nodes t → 32 * (cutTreeNodes t).length ≤ 32 * cap → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hS : recFrame + 8 ≤ S := by omega
  have h48 : 48 ≤ S := Nat.le_trans (by decide) hS
  refine walk0 (g := gJ m0 st.data) H hAr hS hp hk wJ1 rfl rfl rfl rfl rfl rfl hpc ?_ ?_ ⟨rfl, trivial⟩ hr ⟨fun st1 hl hr1 ↦ ?_, trivial⟩
  · intro p hp'
    simp only [atJ1, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl ⟨288, rfl, r14⟩)
    · exact .inr (.inl ⟨3136, rfl, r15⟩)
  · exact fun w hw ↦ absurd hw List.not_mem_nil
  obtain ⟨hM1, frw, rg, rp⟩ := leaf0 H hAr hS hk rfl rfl hl (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) (by decide)
  have hpc1 : st1.pc = Kraken.label! finishLabel ∧ retOf st1.data = Host.addrOf (k + 2792) := hl.2.2
  have hk1 := hM1.kept
  have g1 : reg st1.data .rdi = fr m0 288 := rp .rdi rfl
  have g2 : reg st1.data .rsi = fr m0 3136 := rp .rsi rfl
  generalize ht : (builderRegions (fr m0 3136) np up ups fp B).tail = tl at *
  have hcons : builderRegions (fr m0 3136) np up ups fp B = (fr m0 3136, builderBytes) :: tl := by rw [← ht]; rfl
  obtain ⟨t1, t2, t3⟩ := frame_lent H hk1 hSr (o := 288) (n := 40) (by decide)
  obtain ⟨b1, b2, b3⟩ := frame_lent H hk1 hSr (o := 3136) (n := 328) (by decide)
  have hsame : ∀ a, InRegions (builderRegions (fr m0 3136) np up ups fp B) a → st1.data.dmem.get? a = st.data.dmem.get? a := fun a ⟨r, hr, hin⟩ ↦ by
    rw [hcons] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
      exact (hM1.frame.fr (o := 3136) (n := 328) (by decide) (by decide)) i hi
    · exact hM1.same r (hown r hr) a hin
  have hB1 : BuilderAt st1.data.dmem (fr m0 3136) lanes B np up ups fp := ProverAsm.Commit.X64.Keep.builderAt_congr hB hsame
  have hfl : ∀ f n, fp = some (f, n) → (f, n) ∈ tl := fun f n h ↦ by
    subst h
    rw [← ht]
    simp [builderRegions]
  have hlent : Lent S Sr ps own m0 st1.data ((fr m0 288, cutTreeBytes) :: (fr m0 3136, builderBytes) :: tl) := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨t1, t3⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨b1, b3⟩
    · exact ⟨(hk1.la.2.2 r (hk1.own.live r (hown r hr))).2.1, fun q hq ↦ ⟨.inr (.inr ⟨r, hown r hr, hq⟩), fun hx ↦ hk1.own_stk H (hown r hr) hq (stk_ret H (hk1.callee_ret H (by omega) hSr hx))⟩⟩
  have hnz : ∀ r ∈ (fr m0 288, cutTreeBytes) :: (fr m0 3136, builderBytes) :: tl, ¬ r.2 = 0 := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · show ¬ (40 : Nat) = 0
      decide
    rcases List.mem_cons.mp hr with rfl | hr
    · show ¬ (328 : Nat) = 0
      decide
    · exact Nat.ne_of_gt (hpos r hr)
  have hfo : ∀ o n, 0 < n → o + n + 48 ≤ recFrame → ∀ r ∈ tl, Apart (fr m0 o) n r.1 r.2 := fun o n hn ho r hr ↦ by
    refine Fragment.apart_of_disjoint hn (hpos r hr) (frame_lent H hk1 hSr ho).1 (hlent r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))).1 fun q hq hq' ↦ ?_
    obtain ⟨i, hi, rfl⟩ := slot_of hq
    have hs := slot_cases H hAr (F := recFrame) (by omega) (o := o + i) (by omega)
    exact (hk1.own_src (hown r hr) hq').elim hs.1.1 fun ⟨r, hr, hi⟩ ↦ hs.1.2.2 ⟨r, List.mem_cons_of_mem _ hr, hi⟩
  have hpair : ((fr m0 288, cutTreeBytes) :: (fr m0 3136, builderBytes) :: tl).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ hfo 3136 328 (by decide) (by decide) r hr, hap⟩⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · have n1 := frame_nat H hk1 hS (o := 288) (by decide)
      have n2 := frame_nat H hk1 hS (o := 3136) (by decide)
      show Apart (fr m0 288) 40 (fr m0 3136) 328
      unfold Apart
      omega
    · exact hfo 288 40 (by decide) (by decide) r hr
  have hpre : FinishPre rt Sr lanes σ' B np up ups fp st1.data ∧ FlagsSet st1.data.dmem fp := by
    have hfget : ∀ f n, fp = some (f, n) → ∀ g < n, st1.data.dmem.get? (off f g) = st.data.dmem.get? (off f g) := fun f n h g hg ↦ hM1.same (f, n) (hown _ (hfl f n h)) _ (inRange_lt' hg)
    refine ⟨⟨hk1.rtPre H (by omega) hSr, hk1.rule H (by decide) (by omega), by rw [g2]; exact hB1, by rw [g2]; exact b2, by rw [g1]; exact t2, ?_, ?_, done, ?_⟩, ?_⟩
    · rw [g1, g2, hcons]
      exact hlent.regions H hk1 h48 (by omega) hSr (fun r hr h ↦ absurd h (hnz r hr)) hpair
    · rw [g2, hcons]
      exact fun r hr _ ↦ hk1.own.live r (hown r hr)
    · refine ⟨hfa.1, ?_⟩
      have h2 := hfa.2
      cases fp with
      | none => exact h2
      | some x =>
        obtain ⟨f, n⟩ := x
        obtain ⟨b, e1, e2, e3, e4, e5⟩ := h2
        exact ⟨b, e1, e2, fun g hg ↦ (hfget f n rfl g hg).trans (e3 g hg), e4, e5⟩
    · obtain ⟨f, n, e, h⟩ := hfs
      exact ⟨f, n, e, fun i hi ↦ by rw [hfget f n e i hi]; exact h i hi⟩
  refine call_step (hspec σ' B np up ups fp) hpc1.1 hpre hr1 (fun st2 hpc2 hsp2 hq hr2 ↦ ?_) fun st2 hr2 ha ↦ stop st2 (rec_sub finish_callee hr1 hpc1.1 hr2 ha)
  obtain ⟨⟨σ'', t, nodes, hfin, hpost, hno, htree, cap, hcap, hlive, hle, hh, hstay, hback⟩, hdf⟩ := hq
  rw [g1, g2, hcons] at hpost
  rw [g2, hcons] at hstay
  rw [g1] at hno htree hcap
  have hnpt : (np, 32 * ((2 * B.numLeaves) >>> B.cut - 1)) ∈ tl := by rw [← ht]; simp [builderRegions]
  have hsrc : ∀ q, InRange nodes (32 * cap) q → σ'.own q ∨ (st1.data.dmem.get? q).isNone ∨ InRegions tl q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact (hh.2.2 i hi).1.imp_right fun h ↦ h.imp_right fun h ↦ ⟨_, hnpt, h⟩
  have hcpos : 0 < 32 * cap := (hpost.2.2.1.2.2 _ hlive).2.2.2.2.1
  have hnew : (nodes, 32 * cap) ∉ keep := fun hb ↦ by
    obtain ⟨h1, h2⟩ := hkeep _ hb
    have hq := inRange_self (a := nodes) hcpos
    rcases hsrc nodes hq with h | h | ⟨r, hr, h⟩
    · exact hk1.own_rt h1 hq (.inl h)
    · exact hk1.own_rt h1 hq (.inr (.inl h))
    · exact h2 (live_eq hk1.la (hk1.own.live _ h1) (hk1.own.live r (hown r hr)) hq h ▸ hr)
  classical
  have hM2 := (Mid.start hk1).less (fun b hb ↦ (hkeep b hb).1) |>.call H hAr (L' := [(288, 328)]) (old := tl) (new := (nodes, 32 * cap) :: tl.filter fun b ↦ decide (b ∈ σ''.live)) (own' := (nodes, 32 * cap) :: keep) hSr hpost hsp2 hdf
    (fun b ↦ ?_) (fun b hb ↦ .inl (hown b hb)) (fun b hb ↦ (hkeep b hb).2) (fun q hq ↦ ?_) (fun q hq ho ↦ ?_) (fun q hq ↦ hq) (fun b hb ↦ ?_) (fun b hb ↦ ?_) (List.nodup_cons.mpr ⟨hnew, hnd⟩)
    fun b hb ↦ List.mem_cons_of_mem _ hb
  · refine cont st2 σ'' t nodes cap ?_ (hpc2.trans hpc1.2) ((hpost.1.1 _ rfl).trans (rp .r15 rfl)) hfin htree hle hr2
    simpa only [List.nil_append] using (hM1.less fun b hb ↦ (hkeep b hb).1).trans_keep hM2
  · rw [List.mem_cons, List.mem_filter, decide_eq_true_iff]
    constructor
    · intro h
      by_cases h1 : b ∈ tl
      · exact .inr (.inr ⟨h1, h⟩)
      · exact (hback b h).elim (fun h ↦ .inl ⟨h, h1⟩) fun h ↦ .inr (.inl h)
    · rintro (⟨h1, h2⟩ | rfl | ⟨-, h⟩)
      · exact hstay b h1 (hk1.la.2.2 b h1).2.2.2.2.1 h2
      · exact hlive
      · exact h
  · refine hq.imp (fun hq ↦ ?_) id
    obtain ⟨i, hi, rfl⟩ := slot_of hq
    have hi : i < 40 := hi
    exact ⟨288 + i, Nat.lt_trans (m := 328) (by omega) (by decide), rfl, _, List.mem_singleton.mpr rfl, by simp only; omega, by simp only; omega, by decide⟩
  · refine hq.elim (fun hq ↦ ?_) id
    exact (hno q ⟨_, List.mem_singleton.mpr rfl, hq⟩ ho).elim
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact .inr hsrc
    · exact .inl (hown b (List.mem_filter.mp hb).1)
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact .inr List.mem_cons_self
    · exact .inl (hkeep b hb)

end

end

end ProverAsm.Whir.Rec.Commit
