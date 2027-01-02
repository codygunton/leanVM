module

public import ProverAsm.Whir.Rec.Commit.EncodeBack
public import ProverAsm.Whir.Rec.Commit.Root2
import ProverAsm.Contract.Commit.Equiv
import ProverAsm.Heavy

/-!
# A level's next commitment: from the end of the encode to the new commitment in its place (directives 2780 to 2818, x86-64)

- `commitment_at`: the codeword, the tables and the tree, moved to `2688(%rsp)`, are the commitment of the cut `AtGrind`.
- `root_all`: the builder's copy, `finish`, and the move.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Model.Merkle ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Commit.X64.Finish (FlagsSet)
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)
open ProverAsm.Model.Whir.Recursive (ligeroCommitExt wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges that the stretch writes. -/
def frsR : List (Nat × Nat) := [(0, 8), (288, 328), (400, 408), (432, 440), (960, 968), (2688, 2864), (3136, 3464)]

end

public section

theorem usize_of_word {m0 m : MachineData} [Kraken.Labels] {o v : Nat} (h : FrWord m0 o v m) : UsizeAt m.dmem (fr m0 o) v := ProverAsm.Bus.X64.usizeAt_of_wordAt h (h.2 ▸ wordOf_lt _ _)

theorem off_zero (a : BitVec 64) : off a 0 = a := by unfold off; simp

section
variable [Kraken.Labels] {m0 m m' : MachineData} {own : List (BitVec 64 × Nat)} {L rate n : Nat} {p : Array E} {w ev tb' nodes : BitVec 64} {next : Whir.Level}

/-- **The codeword's record in a later state.** -/
theorem CodeAt.keep {Ls : List (Nat × Nat)} (h : CodeAt m0 L rate p w n m) (hf : FrSame m0 recFrame frN Ls m.dmem m'.dmem) (hc : ([968, 976, 984, 992, 1000, 1008, 1016, 1024].all fun o ↦ clear Ls o) = true) (ho : OwnSame [(w, 8 * n)] m.dmem m'.dmem) :
    CodeAt m0 L rate p w n m' := by
  obtain ⟨deep, maxG, e, xs, c0, c1, c2, c3, c4, c5, c6, c7, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have c := List.all_eq_true.mp hc
  exact ⟨deep, maxG, e, xs, hf.frWord c0 (c _ (by decide)) (by decide), hf.frWord c1 (c _ (by decide)) (by decide), hf.frWord c2 (c _ (by decide)) (by decide), hf.frWord c3 (c _ (by decide)) (by decide), hf.frWord c4 (c _ (by decide)) (by decide),
    hf.frWord c5 (c _ (by decide)) (by decide), hf.frWord c6 (c _ (by decide)) (by decide), hf.frWord c7 (c _ (by decide)) (by decide), h1, h2, h3, h4, h5,
    Eqs.ks (by rw [h5]; exact fun i hi ↦ ho _ (List.mem_singleton_self _) _ (inRange_lt' hi)) h6, h7⟩

/-- **The new commitment in its place.** -/
theorem commitment_at (hf4 : next.fold = 4) (hrt : next.logInvRate = rate) (hL : L ≤ 26) (hc : CodeAt m0 L rate p w n m) (ht : FrWord m0 960 1 m) (hn : NttAt m.dmem (fr m0 1504) ev tb' (L + rate)) {t : CutTree} {cap : Nat}
    (hct : CutTreeModelAt m.dmem (fr m0 288) nodes t) (hl : t.numLeaves = 2 ^ (L + rate)) (hcut : t.cut = cutOf (L + rate))
    (hnd : ∀ j i, t.cut ≤ j → j ≤ L + rate → i < 2 ^ (L + rate - j) → t.node j i = treeNode (L + rate) (ligeroCommitExt p L 4 rate) j i) (hcap : 32 * (cutTreeNodes t).length ≤ 32 * cap)
    (m1 : Moves m.dmem m'.dmem (fr m0 960) (fr m0 2688) 72) (m2 : Moves m.dmem m'.dmem (fr m0 1504) (fr m0 2760) 48) (m3 : Moves m.dmem m'.dmem (fr m0 288) (fr m0 2808) 40) (ho : OwnSame own m.dmem m'.dmem)
    (o1 : (w, 8 * n) ∈ own) (o2 : (ev, 8 * (nttEvals (L + rate)).length) ∈ own) (o3 : (tb', tableBytes * (L + rate)) ∈ own) (o4 : (nodes, 32 * cap) ∈ own) : CommitmentHeld own (fr m0 2688) ⟨ev, tb', nodes⟩ p L next m' ∧
      CodewordBuf m'.dmem (fr m0 2688) = some (w, 8 * n) := by
  obtain ⟨f, r, qs⟩ := next
  obtain rfl : f = 4 := hf4
  obtain rfl : rate = r := hrt.symm
  obtain ⟨deep, maxG, e, xs, c0, c1, c2, c3, c4, c5, c6, c7, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
  have hpw : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hnw : w.toNat + 8 * n ≤ 2 ^ 64 := h5 ▸ h6.1
  have e1 : ∀ o o' : Nat, off (fr m0 o) o' = fr m0 (o + o') := fun o o' ↦ (fr_off o o').symm
  have hE : ∀ {b : BitVec 64 × Nat}, b ∈ own → Eqs m.dmem m'.dmem b.1 b.2 := fun {b} hb i hi ↦ ho b hb _ (inRange_lt' hi)
  have htag : wordOf m.dmem (fr m0 960) 8 = 1 := ht.2
  have hbuf : CodewordBuf m.dmem (fr m0 960) = some (w, 8 * n) := by
    unfold CodewordBuf
    rw [ite_eq_right (by omega), e1, e1, c6.2, c7.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcw : CodewordAt m.dmem (fr m0 960) (L + rate) rate (3 * 2 ^ 4) (fun c ↦ (List.range (2 ^ L)).toArray.map fun x ↦ wordAt p (x * (3 * 2 ^ 4) + c)) [] := by
    refine ⟨by rw [e1]; exact usize_of_word c0, by rw [e1]; exact usize_of_word c1, by rw [e1]; exact usize_of_word c2, deep, maxG, by rw [e1]; exact usize_of_word c3, by rw [e1]; exact usize_of_word c4, h1, h2, .inr (.inl ⟨usize_of_word ht, w, xs, ⟨?_, h6⟩, by omega,
      ⟨e, h3, h5.trans h4⟩, fun r hr l hl ↦ ?_⟩)⟩
    · refine ⟨n, by rw [e1]; exact usize_of_word c5, by rw [e1, e1]; exact usize_of_word c6, by rw [e1, e1, h5]; exact usize_of_word c7, by omega, by omega, h7, h8⟩
    · rw [h5]
      exact h9 r hr l hl
  have hsz : wordOf m'.dmem (fr m0 2688) 8 = 1 := (m1.mono (k := 8) (by decide)).word.trans htag
  have hbuf' : CodewordBuf m'.dmem (fr m0 2688) = some (w, 8 * n) := m1.codewordBuf.trans hbuf
  have hcut' : t.cut ≤ L + rate := by
    rw [hcut]
    unfold cutOf
    split <;> omega
  have hnodes := ProverAsm.Contract.Commit.Equiv.cutTreeNodes_eq t (L + rate) _ hl hcut' hnd
  obtain ⟨t1, t2, t3, t4⟩ := hct
  rw [hnodes, hcut] at t1 t2 hcap
  rw [hcut] at t3
  rw [hl] at t4
  refine ⟨⟨⟨by omega, m1.codeword (by omega) (fun x hx ↦ ?_) hcw, ?_, ?_⟩, fun x hx ↦ ?_, fun q hq ↦ ?_, .inr ⟨_, o2, rfl, Nat.le_refl _⟩, .inr ⟨_, o3, rfl, Nat.le_refl _⟩, .inr ⟨_, o4, rfl, hcap⟩, fun _ deep' hd ↦ ?_⟩, hbuf'⟩
  · rw [hbuf] at hx
    obtain rfl := Option.some.inj hx
    exact hE o1
  · rw [e1]
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hn
    have hl := ProverAsm.Contract.Commit.length_nttTables (L + rate)
    exact ⟨⟨(m2.mono (by decide)).vec a1, (hE o2).ks a2⟩, (m2.sub (o := 24) (k := 24) (by decide)).vec a3, ((hE o3).mono (by rw [hl]; show _ ≤ tableBytes * (L + rate); unfold tableBytes; omega)).ks a4⟩
  · rw [e1]
    exact ⟨(m3.mono (by decide)).vec t1, ((hE o4).mono hcap).digests t2, m3.usizeOff (by decide) t3, m3.usizeOff (by decide) t4⟩
  · rw [hbuf'] at hx
    obtain rfl := Option.some.inj hx
    exact ⟨_, Nat.le_refl _, o1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨_, o2⟩
    · exact ⟨_, o3⟩
    · exact ⟨_, o4⟩
  · have d1 : UsizeAt m'.dmem (off (fr m0 2688) 32) deep := m1.usizeOff (by decide) (by rw [e1]; exact usize_of_word c3)
    obtain rfl : deep' = deep := (usize_word hd).symm.trans (usize_word d1)
    have hp26 : 2 ^ (L + rate - deep') ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨by show 3 * 2 ^ 4 * 2 ^ (L + rate - deep') ≤ 2 ^ 55; omega, e, h3, ?_⟩
    have d2 : UsizeAt m'.dmem (off (fr m0 2688) 64) n := m1.usizeOff (by decide) (by rw [e1]; exact usize_of_word c7)
    rw [usize_word d2, h4]
    show 48 * 2 ^ e = 3 * 2 ^ 4 * 2 ^ e
    omega

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {lanes L rate k kd nf n : Nat} {p : Array E} {f w ev tb' np up : BitVec 64} {ups : List (BitVec 64)} {ws : List (Nat × Nat)} {st s0 : MachineState}
  {next : Whir.Level}

/-- **From 2780 to 2818.** -/
theorem root_all (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hp : Placed recCode k) (hpd : Placed spanCode kd) (hcopy : MemcpySpec rt Sr)
    (hfin : ∀ σ st np up ups fp, SpecOrAbort (Kraken.label! finishLabel) (fun m ↦ FinishPre rt Sr lanes σ st np up ups fp m ∧ FlagsSet m.dmem fp) fun m m' ↦ FinishPostCap rt Sr σ st np up ups fp m m' ∧ m'.df = false)
    (hSr : Sr + (recFrame + 8) ≤ S) (hS4 : 40 + (recFrame + 8) ≤ S) (hN : Encoded rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 lanes L rate p ws σ' lines' ev tb' np up ups f nf w n st.data) (hL : L ≤ 26) (hf4 : next.fold = 4)
    (hrt : next.logInvRate = rate) (w784 : (784, 0) ∈ ws) (w752 : (752, 2) ∈ ws) (w40 : (40, 2 ^ (L + rate)) ∈ ws) (w224 : (224, 16) ∈ ws) (hws : ∀ w ∈ ws, clear frsR w.1 = true) (hpc : st.pc = Host.addrOf (k + 2780)) (hr : Reaches s0 st)
    {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' nodes cap, Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines' ((nodes, 32 * cap) :: (w, 8 * n) :: (tabBlocks ev tb' (L + rate) ++ own1)) (frsF ++ frsG ++ frsR) st'.data → st'.pc = Host.addrOf (k + 2818) →
      reg st'.data .r15 = fr m0 3136 → CommitmentHeld ((nodes, 32 * cap) :: (w, 8 * n) :: (tabBlocks ev tb' (L + rate) ++ own1)) (fr m0 2688) ⟨ev, tb', nodes⟩ p L next st'.data → CodewordBuf st'.data.dmem (fr m0 2688) = some (w, 8 * n) → FrWord m0 2848 (2 ^ (L + rate)) st'.data → FrWord m0 2856 16 st'.data →
      FrWords m0 ws st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hS : recFrame + 8 ≤ S := by omega
  have hk := hN.mid.kept
  refine root_copy H hAr hp hcopy hSr hk hpc hr (tg := 1) (by rw [hN.rax]; rfl) hN.r12 hN.r14 hN.r15 fun st1 hM1 hpc1 r14 r15 w960 w400 w432 hb hr1 ↦ ?_
  have hnd := own_nodup hk.own hk.la
  have hsame : ∀ b ∈ (f, nf) :: builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes), b ∈ (f, nf) :: (w, 8 * n) :: (builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) ++ (tabBlocks ev tb' (L + rate) ++ own1)) := fun b hb ↦ by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb))
  obtain ⟨B', done, t, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hN.built.keep hM1.frame (by decide) (hM1.same.sub hsame)
  have hcp : BuilderAt st1.data.dmem (fr m0 3136) lanes B' np up ups (some (f, nf)) := ProverAsm.Commit.X64.Keep.builderAt_copy h1 fun i hi ↦ (hb i hi).trans ((hM1.frame.fr (o := 1168) (n := 328) (by decide) (by decide)) i hi).symm
  have hpos := ProverAsm.Commit.X64.Keep.builderRegions_pos hcp h2
  have htl : (builderRegions (fr m0 3136) np up ups (some (f, nf)) B').tail = builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) ++ [(f, nf)] := by
    have e : (builderRegions (fr m0 3136) np up ups (some (f, nf)) B').tail = (builderRegions (fr m0 1168) np up ups none B').tail ++ [(f, nf)] := by simp [builderRegions]
    rw [e, ← h5]
    refine congrArg (· ++ [(f, nf)]) ?_
    exact (List.filter_eq_self.mpr fun r hr ↦ decide_eq_true (hpos r (by rw [e]; exact List.mem_append_left _ hr))).symm
  obtain ⟨n1, n2⟩ := List.nodup_cons.mp hnd
  obtain ⟨n3, n4⟩ := List.nodup_cons.mp n2
  obtain ⟨n5, n6, n7⟩ := List.nodup_append.mp n4
  have hown : ∀ r ∈ (builderRegions (fr m0 3136) np up ups (some (f, nf)) B').tail, r ∈ (f, nf) :: (w, 8 * n) :: (builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) ++ (tabBlocks ev tb' (L + rate) ++ own1)) := fun r hr ↦ by
    rw [htl] at hr
    refine hsame r ?_
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_cons_of_mem _ hr
    · rw [List.mem_singleton.mp hr]; exact List.mem_cons_self
  have htn : (builderRegions (fr m0 3136) np up ups (some (f, nf)) B').tail.Nodup := by
    rw [htl]
    refine List.nodup_append.mpr ⟨n5, List.nodup_singleton _, fun x hx y hy e ↦ ?_⟩
    obtain rfl := List.mem_singleton.mp hy
    exact n1 (List.mem_cons_of_mem _ (List.mem_append_left _ (e ▸ hx)))
  have hk1 := hM1.kept
  have hap : (builderRegions (fr m0 3136) np up ups (some (f, nf)) B').tail.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := List.Pairwise.imp_of_mem (fun {r r'} hr hr' hne ↦
    apart_blocks hk1 (hown r hr) (hown r' hr') hne (hpos r hr) (Nat.le_refl _) (hpos r' hr') (Nat.le_refl _)) htn
  have hkeep : ∀ b ∈ (w, 8 * n) :: (tabBlocks ev tb' (L + rate) ++ own1), b ∈ (f, nf) :: (w, 8 * n) :: (builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) ++ (tabBlocks ev tb' (L + rate) ++ own1)) ∧
      b ∉ (builderRegions (fr m0 3136) np up ups (some (f, nf)) B').tail := fun b hb ↦ by
    rw [htl]
    rcases List.mem_cons.mp hb with rfl | hb
    · refine ⟨List.mem_cons_of_mem _ List.mem_cons_self, fun h ↦ ?_⟩
      rcases List.mem_append.mp h with h | h
      · exact n3 (List.mem_append_left _ h)
      · exact n1 (List.mem_singleton.mp h ▸ List.mem_cons_self)
    · refine ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb)), fun h ↦ ?_⟩
      rcases List.mem_append.mp h with h | h
      · exact n7 b h b hb rfl
      · exact n1 (List.mem_singleton.mp h ▸ List.mem_cons_of_mem _ (List.mem_append_right _ hb))
  refine root_finish H hAr hp hfin hSr hk1 hpc1 hr1 r14 r15 hcp h2 h3 hpos hown hap hkeep (List.nodup_cons.mpr ⟨fun h ↦ n3 (List.mem_append_right _ h), n6⟩) stop fun st2 σ2 t' nodes cap hM2 hpc2 r15' ht' hct hcap hr2 ↦ ?_
  obtain rfl : t' = t := Option.some.inj (ht'.symm.trans h6)
  have hM12 := (hM1.less fun b hb ↦ (hkeep b hb).1).trans_keep hM2
  have hw2 : FrWords m0 ws st2.data := hN.words.keep (hM12.frame.mono (L' := frsR) (by decide)) hws
  refine root_move H hAr hp hpd hS4 hM2.kept hpc2 hr2 r15' (hw2 _ w784).2 (hw2 _ w752).2 fun st3 hM3 hpc3 r15'' m1 m2 m3 m4 m5 hr3 ↦ ?_
  have hsubT : ∀ b ∈ tabBlocks ev tb' (L + rate), b ∈ (w, 8 * n) :: (tabBlocks ev tb' (L + rate) ++ own1) := fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hb)
  have hc2 : CodeAt m0 L rate p w n st2.data := hN.code.keep hM12.frame (by decide) (hM12.same.sub fun b hb ↦ by rw [List.mem_singleton.mp hb]; exact List.mem_cons_self)
  have hn2 : NttAt st2.data.dmem (fr m0 1504) ev tb' (L + rate) := Eqs.ntt (hM12.frame.fr (o := 1504) (n := 48) (by decide) (by decide)) (fun i hi ↦ hM12.same _ (hsubT _ List.mem_cons_self) _ (inRange_lt' hi))
    (fun i hi ↦ hM12.same _ (hsubT _ (List.mem_cons_of_mem _ List.mem_cons_self)) _ (inRange_lt' hi)) hN.ntt
  obtain ⟨hcom, hcb⟩ := commitment_at (own := (nodes, 32 * cap) :: (w, 8 * n) :: (tabBlocks ev tb' (L + rate) ++ own1)) hf4 hrt hL hc2 (hM2.word w960 (by decide) (by decide)) hn2 hct h7 h8 h9 hcap m1 m2 m3 hM3.same
    (List.mem_cons_of_mem _ List.mem_cons_self) (List.mem_cons_of_mem _ (hsubT _ List.mem_cons_self)) (List.mem_cons_of_mem _ (hsubT _ (List.mem_cons_of_mem _ List.mem_cons_self))) List.mem_cons_self
  have hsubo : ∀ b ∈ own1, b ∈ (w, 8 * n) :: (tabBlocks ev tb' (L + rate) ++ own1) := fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hb)
  have h123 := hM12.trans_keep (hM3.less fun b hb ↦ List.mem_cons_of_mem _ hb)
  have hfr := h123.frame.mono (L' := frsR) (by decide)
  have hall := hN.mid.trans_keep (h123.less hsubo)
  have hw3 := hN.words.keep hfr hws
  have mw : ∀ {o o' v : Nat}, Moves st2.data.dmem st3.data.dmem (fr m0 o) (fr m0 o') 8 → FrWord m0 o v st2.data → FrWord m0 o' v st3.data := fun h hw ↦ ProverAsm.Bus.X64.wordAt_of_usizeAt (h.usize (usize_of_word hw))
  exact cont st3 σ2 nodes cap ⟨⟨hall.kept, hN.mid.frame.trans hfr, hall.same, hall.sub⟩, hall.state⟩ hpc3 r15'' hcom hcb (mw m4 (hw2 _ w40).2) (mw m5 (hw2 _ w224).2) hw3 hr3

end

end

#guard_axioms commitment_at
#guard_axioms root_all

end ProverAsm.Whir.Rec.Commit
