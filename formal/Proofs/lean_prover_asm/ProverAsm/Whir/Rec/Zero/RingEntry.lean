module

public import ProverAsm.Whir.Rec.Zero.RingTables
public import ProverAsm.Whir.Rec.Zero.DropKit
import all ProverAsm.Whir.Rec.Zero.RingWalks
import ProverAsm.Whir.Rec.Zero.LayArith
import ProverAsm.Whir.Rec.OpenLater.Pre
import ProverAsm.Whir.Rec.Weights.FoldKit
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Whir.Rec.OpenFirst.Mid8
import ProverAsm.Whir.Rec.Kit.WideWalk
import ProverAsm.Heavy

/-!
# A ring's entry is written (x86-64)

`point_freed`: from directive 1314 to 1329: the weights' tables move to words 960 and 1016, the copy of the point is freed. `entry_written`: from 1329 to 1333 (`AtRings`): the entry is in its buffer, the loop over the one ring ends.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Model.Whir.StackOpen (Ring)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The tables of a ring, made**: the two factors of `eq`, at `lo` and `hi`; those of its weights, whose headers are at `fa` and `fb`, in the blocks `FA` and `FB`. -/
structure Made (a : RecArgs) (threads : Nat) (r : Ring) (Y : List (BitVec 64 × Nat)) (lo hi fa fb : BitVec 64) (nl nh : Nat) (FA FB : List (BitVec 64 × Nat)) (d : DataMem) : Prop where
  lo : TabHeld Y lo nl (a.loPart r) d
  hi : TabHeld Y hi nh (a.hiPart r) d
  foldA : FoldH Y d fa (a.foldA threads r) ∧ foldBlocks d fa = FA
  foldB : FoldH Y d fb (a.foldB threads r) ∧ foldBlocks d fb = FB

end

public section

theorem FoldH.move {own : List (BitVec 64 × Nat)} {d d' : DataMem} {x y : BitVec 64} {w : Array E} (h : FoldH own d x w) (hs : OwnSame own d d') (hm : Moves d d' x y 56) : FoldH own d' y w := by
  obtain ⟨g1, e1⟩ := h.tabs.move (elem' := fun _ _ ↦ True) hs (hm.mono (by decide)) fun _ _ _ _ ↦ trivial
  obtain ⟨g2, e2⟩ := h.nibs.move (elem' := fun _ _ ↦ True) hs (hm.sub (o := 24) (k := 24) (by decide)) fun _ _ _ _ ↦ trivial
  refine ⟨g1, ?_, g2, ?_, hm.usizeOff (by decide) h.chunks⟩
  · rw [e1]
    exact (Eqs.ofOwn hs h.tabs.2).bytes (by rw [length_lookup, List.length_replicate]) h.tabsAt
  · rw [e2]
    exact (Eqs.ofOwn hs h.nibs.2).bytes (by rw [length_nibble, List.length_replicate]) h.nibsAt

theorem foldBlocks_moves {d d' : DataMem} {x y : BitVec 64} (h : Moves d d' x y 56) : foldBlocks d' y = foldBlocks d x := by
  unfold foldBlocks
  rw [blkAt_moves (h.mono (by decide)), blkAt_moves (h.sub (o := 24) (k := 24) (by decide))]

theorem Made.move {a : RecArgs} {threads : Nat} {r : Ring} {Y FA FB : List (BitVec 64 × Nat)} {lo hi fa fb fa' fb' : BitVec 64} {nl nh : Nat} {d d' : DataMem} (h : Made a threads r Y lo hi fa fb nl nh FA FB d) (hs : OwnSame Y d d')
    (ha : Moves d d' fa fa' 56) (hb : Moves d d' fb fb' 56) : Made a threads r Y lo hi fa' fb' nl nh FA FB d' :=
  ⟨h.lo.keep (new := []) hs fun _ hb ↦ hb, h.hi.keep (new := []) hs fun _ hb ↦ hb, ⟨h.foldA.1.move hs ha, (foldBlocks_moves ha).trans h.foldA.2⟩, ⟨h.foldB.1.move hs hb, (foldBlocks_moves hb).trans h.foldB.2⟩⟩

/-- **The `Vec` of a table**, from its three words. -/
theorem TabHeld.vec {X : List (BitVec 64 × Nat)} {p q : BitVec 64} {n : Nat} {z : List E} {d : DataMem} (h : TabHeld X p n z d) (hn : n ≤ 24) (w0 : WordAt d q 8 (2 ^ n)) (w8 : WordAt d (off q 8) 8 p.toNat) (w16 : WordAt d (off q 16) 8 (2 ^ n)) :
    VecH X d q 24 8 (EAt d) (eqTable z).toList ∧ blkAt d q 24 = [tabBlock p n] := by
  have h24 : 2 ^ n ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) hn
  have h0 : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have hlen : (eqTable z).toList.length = 2 ^ n := by rw [Array.length_toList, ProverAsm.Mle.eqTable_size, h.len]
  have e8 : pw d q = p := by rw [pw, w8.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have u16 : Commit.UsizeAt d (off q 16) (eqTable z).toList.length := by rw [hlen]; exact ProverAsm.Bus.X64.usizeAt_of_wordAt w16 (by omega)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [e8]
    exact ⟨⟨2 ^ n, ProverAsm.Bus.X64.usizeAt_of_wordAt w0 (by omega), Nat.le_of_eq hlen, by omega⟩, ProverAsm.Bus.X64.usizeAt_of_wordAt w8 p.isLt, u16, h.tab.ptr.1, h.tab.ptr.2, h.tab.wrap, h.tab.at_⟩
  · rw [e8, hlen]
    exact .inr ⟨_, h.held, rfl, Nat.le_refl _⟩
  · unfold blkAt
    rw [w0.2, ite_eq_right (by omega), w8.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem mem_last {α : Type} (x : α) (A B C : List α) : x ∈ (A ++ [x]) ++ B ++ C := mem_left (List.mem_append_right _ (List.mem_singleton_self _))

theorem not_mem_mid {α : Type} {x : α} {A B : List α} (h : ((A ++ [x]) ++ B).Nodup) : x ∉ A ++ B := by
  rw [List.append_assoc, List.singleton_append] at h
  exact (List.nodup_cons.mp ((List.perm_middle).nodup_iff.mp h)).1

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ2 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m m' : MachineData} {lines l2 : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {k threads : Nat} {st s0 : MachineState} {R : MachineState → Prop} {X Y FA FB : List (BitVec 64 × Nat)} {r : Ring} {x rp pt lo hi : BitVec 64} {nl nh : Nat}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Ring'" => RingBase rt S σ T pool wp tb cell sc a m0

/-- **From directive 1314 to 1329**: the copy of the point is freed. -/
theorem point_freed (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (h10 : 10 ≤ r.point.length)
    (h : Ring' σ' lines pb sp threads r x rp X st.data) (hX : ((pt, 24 * a.win r) :: Y).Perm X) {Y0 : List (BitVec 64 × Nat)} (hY0 : ∀ b ∈ Y0, b ∈ Y) (hm : Made a threads r Y0 lo hi (fr m0 1504) (fr m0 1680) nl nh FA FB st.data.dmem)
    (w88 : FrWord m0 88 pt.toNat st.data) (w464 : FrWord m0 464 (2 ^ nh) st.data) (w96 : FrWord m0 96 hi.toNat st.data) (rbx : reg st.data .rbx = BitVec.ofNat 64 (2 ^ nl)) (r15 : reg st.data .r15 = lo) (rbp : reg st.data .rbp = BitVec.ofNat 64 (2 ^ nl)) (r12 : reg st.data .r12 = BitVec.ofNat 64 (2 ^ nh))
    (hpc : st.pc = Host.addrOf (k + 1314)) (hr : Reaches s0 st)
    (cont : ∀ st' σ2, Ring' σ2 lines pb sp threads r x rp Y st'.data → Made a threads r Y0 lo hi (fr m0 960) (fr m0 1016) nl nh FA FB st'.data.dmem → FrWord m0 464 (2 ^ nh) st'.data → FrWord m0 96 hi.toNat st'.data → FrWord m0 184 lo.toNat st'.data →
      reg st'.data .rbx = BitVec.ofNat 64 (2 ^ nl) → reg st'.data .rbp = BitVec.ofNat 64 (2 ^ nl) → reg st'.data .r12 = BitVec.ofNat 64 (2 ^ nh) → st'.pc = Host.addrOf (k + 1329) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf' : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have Z := zero_sizes hE threads
  obtain ⟨z1, z2, -⟩ := Z.mu
  have hw10 : 10 ≤ a.win r := by unfold RecArgs.win; rw [Z.terms.1]; omega
  have hw24 : a.win r ≤ 24 := by unfold RecArgs.win; rw [Z.terms.1]; omega
  have hk := h.base.kept
  have hYX : ∀ b ∈ Y, b ∈ X := fun b hb ↦ hX.subset (List.mem_cons_of_mem _ hb)
  have hsub : ∀ b ∈ Y ++ laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks), b ∈ X ++ laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks) := fun b hb ↦ by
    simp only [List.mem_append] at hb ⊢
    rcases hb with (hb | hb) | hb
    · exact .inl (.inl (hYX b hb))
    · exact .inl (.inr hb)
    · exact .inr hb
  have hperm : ((pt, 24 * a.win r) :: (Y ++ laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks))).Perm (X ++ laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks)) := (hX.append_right _).append_right _
  obtain ⟨hEg, hgw⟩ := got_region H hk (l := "free") (by decide)
  let wa : Nat → BitVec 64 := fun j ↦ BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 (1504 + 8 * j)) 8)
  let wb : Nat → BitVec 64 := fun j ↦ BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 (1680 + 8 * j)) 8)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) ([gotAddr "free", BitVec.ofNat 64 (a.win r), lo, pt] ++ (List.replicate 8 0 ++ ((List.range 7).map wa ++ (List.range 7).map wb)))
  have hA : WideAt m0 recFrame [(gotAddr "free", 8)] atR8 g := rfl
  have sa : ∀ j < 7, FrWord m0 (1504 + 8 * j) (wa j).toNat st.data := fun j hj ↦ frame_self H hAr hk (by omega) (by omega)
  have sb : ∀ j < 7, FrWord m0 (1680 + 8 * j) (wb j).toNat st.data := fun j hj ↦ frame_self H hAr hk (by omega) (by omega)
  have ga : ∀ j < 7, g (30 + j) = wa j := fun j hj ↦ by interval_cases j <;> rfl
  have gb : ∀ j < 7, g (37 + j) = wb j := fun j hj ↦ by interval_cases j <;> rfl
  refine seg_walk H hS hp hk wR8 hA hEg hpc (fun q hq ↦ ?_) (fun w' hw' ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, rfl, trivial⟩ hr ⟨fun s1 hl _ ↦ ?_, fun s1 hl r1 ↦ ?_, trivial⟩
  · simp only [atR8, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr h.r13)
    · exact .inr (.inr r15)
  · unfold atR8 at hw'
    rcases List.mem_append.mp hw' with hw' | hw'
    · rcases List.mem_append.mp hw' with hw' | hw'
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw'
        have hj := List.mem_range.mp hj
        refine ⟨rfl, .inl ⟨rfl, Nat.le_add_left _ _, ?_⟩⟩
        have h1 := sa j hj
        rw [← ga j hj] at h1
        exact h1
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw'
        have hj := List.mem_range.mp hj
        refine ⟨rfl, .inl ⟨rfl, Nat.le_add_left _ _, ?_⟩⟩
        have h1 := sb j hj
        rw [← gb j hj] at h1
        exact h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl
      · exact ⟨rfl, .inl ⟨rfl, by decide, w88⟩⟩
      · exact ⟨rfl, .inr ⟨0, _, rfl, rfl, hgw⟩⟩
  · obtain rfl := List.mem_singleton.mp hq
    exact ⟨0, _, rfl, rfl, rfl⟩
  · have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 (a.win r)) (BitVec.ofNat 64 (a.win r))) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [and_self64, eq_nat64 (by omega) (by decide), decide_eq_true_eq] at h1
    omega
  obtain ⟨M1, w1, g1, -⟩ := seg_leaf H hAr hS hk hA hEg hsub hl (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8), (0, 192, 200), (0, 968, 1080)]) rfl (by omega) (by decide +kernel) fun q hq ↦ .inl (by revert q; decide)
  have h7a : ∀ j < 7, hasWord atR8 wR8.S1 0 (960 + 8 * j + 8) (.var (30 + j)) = true := by decide +kernel
  have h7b : ∀ j < 7, hasWord atR8 wR8.S1 0 (1016 + 8 * j + 8) (.var (37 + j)) = true := by decide +kernel
  have mva : Moves st.data.dmem s1.data.dmem (fr m0 1504) (fr m0 960) 56 := moves_words (n := 7) fun j hj ↦ ⟨(wa j).toNat, by rw [← fr_off]; exact sa j hj, by
    have h1 : FrWord m0 (960 + 8 * j) (g (30 + j)).toNat s1.data := w1 (h7a j hj)
    rw [← fr_off, ← ga j hj]
    exact h1⟩
  have mvb : Moves st.data.dmem s1.data.dmem (fr m0 1680) (fr m0 1016) 56 := moves_words (n := 7) fun j hj ↦ ⟨(wb j).toNat, by rw [← fr_off]; exact sb j hj, by
    have h1 : FrWord m0 (1016 + 8 * j) (g (37 + j)).toNat s1.data := w1 (h7b j hj)
    rw [← fr_off, ← gb j hj]
    exact h1⟩
  have M1' := mid_order M1 (own' := (pt, 24 * a.win r) :: (Y ++ laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks))) (fun b hb ↦ hperm.subset hb) (hperm.nodup_iff.mpr (own_nodup hk.own hk.la)) fun b hb ↦ List.mem_cons_of_mem _ hb
  refine free_mid hfree H hAr hSr ((Mid.start M1'.kept).less fun b hb ↦ List.mem_cons_of_mem (pt, 24 * a.win r) hb) (fun _ hb ↦ hb) (g1 .rdi rfl) hl.2.2.1 r1 fun s2 σ2 M2 p2 g2 r2 ↦ ?_
  have M := M1'.trans_keep M2
  have mk : ∀ {d : DataMem} {p : BitVec 64} {o : Nat}, Moves d s1.data.dmem p (fr m0 o) 56 → clear [] o 56 = true → o + 56 ≤ frN → Moves d s2.data.dmem p (fr m0 o) 56 := fun hm hc ho i hi ↦ (M2.frame.fr hc ho i hi).trans (hm i hi)
  have hB : Ring' σ2 lines pb sp threads r x rp Y s2.data := h.keep M rfl (fun _ hb ↦ mem_right hb) (by decide +kernel) ((g2 .r13 rfl).trans ((g1 .r13 rfl).trans h.r13.symm)) ((g2 .r14 rfl).trans (g1 .r14 rfl))
  exact cont s2 σ2 hB (hm.move (M.same.sub fun b hb ↦ mem_left (hY0 b hb)) (mk mva (by decide) (by decide)) (mk mvb (by decide) (by decide)))
    (M.frame.frWord w464 (by decide) (by decide)) (M.frame.frWord w96 (by decide) (by decide)) (M2.frame.frWord (w1 (o := 184) (v := .var 20) (by decide +kernel)) (by decide) (by decide))
    ((g2 .rbx rfl).trans ((g1 .rbx rfl).trans rbx)) ((g2 .rbp rfl).trans ((g1 .rbp rfl).trans rbp)) ((g2 .r12 rfl).trans ((g1 .r12 rfl).trans r12)) (p2.trans hl.2.2.2) r2

/-- **From directive 1329 to 1333**: the entry is written, `AtRings`. -/
theorem entry_written (hp : Placed recCode k) (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hsh : TermsShape a.μ a.B.terms) (hrs : a.B.terms.rings = [r]) {Y0 : List (BitVec 64 × Nat)} (hY : Y0 = [tabBlock lo nl, tabBlock hi nh] ++ FA ++ FB)
    (h : Ring' σ' lines pb sp threads r x rp (Y0 ++ [(x, 176)]) st.data) (hm : Made a threads r Y0 lo hi (fr m0 960) (fr m0 1016) nl nh FA FB st.data.dmem) (hnl : nl ≤ 24) (hnh : nh ≤ 24)
    (w464 : FrWord m0 464 (2 ^ nh) st.data) (w96 : FrWord m0 96 hi.toNat st.data) (w184 : FrWord m0 184 lo.toNat st.data) (rbx : reg st.data .rbx = BitVec.ofNat 64 (2 ^ nl)) (rbp : reg st.data .rbp = BitVec.ofNat 64 (2 ^ nl)) (r12 : reg st.data .r12 = BitVec.ofNat 64 (2 ^ nh))
    (hpc : st.pc = Host.addrOf (k + 1329)) (hr : Reaches s0 st) (cont : ∀ st', AtRings rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads st'.data → st'.pc = Host.addrOf (k + 1333) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf' : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have Z := zero_sizes hE threads
  obtain ⟨z1, z2, -⟩ := Z.mu
  have hw24 : a.win r ≤ 24 := by unfold RecArgs.win; rw [Z.terms.1]; omega
  have hk := h.base.kept
  have hl2 : 2 ^ nl < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hh2 : 2 ^ nh < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hxo : (x, 176) ∈ (Y0 ++ [(x, 176)]) ++ laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks) := mem_last _ _ _ _
  -- The ring.
  have w1272 : FrWord m0 1272 rp.toNat st.data := h.words (1272, rp.toNat) (List.mem_of_getElem? (i := 9) rfl)
  obtain ⟨hRg, hRh⟩ := ring_at (terms_now hE h.base h.lanes.terms) hrs
  have erp : pw st.data.dmem (fr m0 1264) = rp := by rw [pw, ← fr_off, w1272.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [erp] at hRg hRh
  obtain ⟨-, vx, -⟩ := hRg
  obtain ⟨b, hb, eb, hb120⟩ : ∃ b ∈ stayBlocks a m0.dmem, b.1 = rp ∧ 120 ≤ b.2 := by
    rcases hRh with h | ⟨b, hb, h1, h2⟩
    · exact absurd h (by decide)
    · exact ⟨b, hb, h1, h2⟩
  have hnd := own_nodup hk.own hk.la
  have hnd' : ((Y0 ++ [(x, 176)]) ++ (laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks))).Nodup := by rwa [List.append_assoc] at hnd
  have hxn := not_mem_mid hnd'
  have hbo : b ∈ (Y0 ++ [(x, 176)]) ++ laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks) := List.mem_append_right _ (List.mem_append_left _ hb)
  have hbx : (x, 176) ≠ b := fun e ↦ hxn (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (e ▸ hb))))
  have hEr : Extra S m0 st.data [(rp, 120)] := by
    have := extra_one H hk hbo (o := 0) (n := 120) (by decide) (by omega)
    rwa [show off b.1 0 = rp from (BitVec.add_zero b.1).trans eb] at this
  have hEx1 : Extra S m0 st.data [(x, 176)] := by
    have := extra_one H hk hxo (o := 0) (n := 176) (by decide) (show 0 + 176 ≤ 176 by decide)
    rwa [show off (x, 176).1 0 = x from BitVec.add_zero _] at this
  have hEx : Extra S m0 st.data [(x, 176), (rp, 120)] := hEx1.cons hEr fun r' hr' ↦ by
    obtain rfl := List.mem_singleton.mp hr'
    have := ProverAsm.Whir.Rec.OpenLater.own_apart hk.own hxo hbo hbx
    rw [eb] at this
    unfold Apart at this ⊢
    simp only at this ⊢
    omega
  let wa : Nat → BitVec 64 := fun j ↦ BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 (960 + 8 * j)) 8)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) ([x, rp, BitVec.ofNat 64 (a.win r), BitVec.ofNat 64 (2 ^ nl), BitVec.ofNat 64 (2 ^ nl), BitVec.ofNat 64 (2 ^ nh), BitVec.ofNat 64 r.xOffset, lo, BitVec.ofNat 64 (2 ^ nh), hi, BitVec.ofNat 64 0, BitVec.ofNat 64 1] ++
    ((List.range 14).map wa ++ [tb + addrOf inTaskDtpoffLabel]))
  have hA : WideAt m0 recFrame [(x, 176), (rp, 120)] atR9 g := rfl
  have sa : ∀ j < 14, FrWord m0 (960 + 8 * j) (wa j).toNat st.data := fun j hj ↦ frame_self H hAr hk (by omega) (by omega)
  have ga : ∀ j < 14, g (30 + j) = wa j := fun j hj ↦ by interval_cases j <;> rfl
  have nw : ∀ {o n : Nat}, n < 2 ^ 64 → FrWord m0 o n st.data → FrWord m0 o (BitVec.ofNat 64 n).toNat st.data := fun hn hw ↦ by rwa [nat64 hn]
  have b2 : (atR9.envAt k g st.data).base 2 = rp := wide_base' (i := 1) hA rfl
  have w48 : FrWord m0 48 (off rp 112).toNat st.data := h.words (48, (off rp 112).toNat) (List.mem_of_getElem? (i := 7) rfl)
  have w16 : FrWord m0 16 0 st.data := h.words (16, 0) (List.mem_of_getElem? (i := 6) rfl)
  have w224 : FrWord m0 224 1 st.data := h.words (224, 1) (List.mem_of_getElem? (i := 8) rfl)
  have w400 : FrWord m0 400 1 st.data := h.words (400, 1) (List.mem_of_getElem? (i := 4) rfl)
  have w408 : FrWord m0 408 x.toNat st.data := h.words (408, x.toNat) (List.mem_of_getElem? (i := 5) rfl)
  refine seg_walk H hS hp hk wR9 hA hEx hpc (fun q hq ↦ ?_) (fun w' hw' ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, trivial, trivial⟩ hr ⟨fun s1 hl r1 ↦ ?_, fun s1 hl _ ↦ ?_, trivial⟩
  · simp only [atR9, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr h.r13)
    · exact .inr (.inr rbx)
    · exact .inr (.inr rbp)
    · exact .inr (.inr r12)
    · refine .inr (.inr (h.r14.trans ?_))
      show _ = (atR9.envAt k g st.data).base 1 + BitVec.ofInt 64 0
      rw [wide_base' (i := 0) (r := (x, 176)) hA rfl, ofInt0]
  · unfold atR9 at hw'
    rcases List.mem_append.mp hw' with hw' | hw'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨rfl, .inl ⟨rfl, by decide, ?_⟩⟩
        have e : (Sym.ptr 2 112).eval (atR9.envAt k g st.data) = off rp 112 := congrArg (· + BitVec.ofInt 64 112) b2
        rw [show (fw 48 (.ptr 2 112)).v = .ptr 2 112 from rfl, e]
        exact w48
      · refine ⟨rfl, .inr ⟨1, _, rfl, rfl, ?_⟩⟩
        have h1 := ProverAsm.Bus.X64.wordAt_of_usizeAt vx
        rw [← nat64 vx.1] at h1
        exact h1
      · exact ⟨rfl, .inl ⟨rfl, by decide, w184⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, nw hh2 w464⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, w96⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, w16⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, w224⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, h.more (8, _) List.mem_cons_self⟩⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw'
      have hj := List.mem_range.mp hj
      refine ⟨rfl, .inl ⟨rfl, Nat.le_add_left _ _, ?_⟩⟩
      have h1 := sa j hj
      rw [← ga j hj] at h1
      exact h1
  swap
  · refine absurd ((?_ : _ = true).symm.trans hl.2.1.1) (by decide)
    show CmpOp.apply .eq .W64 (BitVec.ofNat 64 1) (BinOp.apply .add .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1)) = true
    decide
  have hsub : ∀ b ∈ Y0 ++ (laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks)), b ∈ (Y0 ++ [(x, 176)]) ++ laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks) := fun b hb ↦ by
    rcases List.mem_append.mp hb with hb | hb
    · exact mem_left (List.mem_append_left _ hb)
    · exact mem_right hb
  obtain ⟨M1, -, g1, -⟩ := seg_leaf H hAr hS hk hA hEx hsub hl (f' := recFrame) (o := 8) (lim := [(1, 0, 176)]) rfl (by omega) (by decide +kernel) fun q hq ↦ by
    obtain rfl := List.mem_singleton.mp hq
    exact .inr ⟨0, (x, 176), rfl, rfl, Nat.le_refl _, (x, 176), hxo, hxn, fun _ h ↦ h⟩
  have wd : ∀ {o : Nat} {y : Sym}, hasWord atR9 wR9.S0 1 o y = true → WordAt s1.data.dmem (off x o) 8 (y.eval (atR9.envAt k g st.data)).toNat := fun h ↦ wide_word (r := (x, 176)) hA hl (i := 0) h rfl
  have nwd : ∀ {o n : Nat}, n < 2 ^ 64 → WordAt s1.data.dmem (off x o) 8 (BitVec.ofNat 64 n).toNat → WordAt s1.data.dmem (off x o) 8 n := fun hn hw ↦ by rwa [nat64 hn] at hw
  have h14 : ∀ j < 14, hasWord atR9 wR9.S0 1 (48 + 8 * j) (.var (30 + j)) = true := by decide +kernel
  have mv : Moves st.data.dmem s1.data.dmem (fr m0 960) (off x 48) 112 := moves_words (n := 14) fun j hj ↦ ⟨(wa j).toNat, by rw [← fr_off]; exact sa j hj, by
    have h1 := wd (h14 j hj)
    rw [off_off, ← ga j hj]
    exact h1⟩
  have mva : Moves st.data.dmem s1.data.dmem (fr m0 960) (off x 48) 56 := mv.mono (by decide)
  have mvb : Moves st.data.dmem s1.data.dmem (fr m0 1016) (off x 104) 56 := by
    have h1 := mv.sub (o := 56) (k := 56) (by decide)
    rwa [off_off, ← fr_off] at h1
  have hm1 := hm.move (M1.same.sub fun b hb ↦ List.mem_append_left _ hb) mva mvb
  have e0 : off x 0 = x := BitVec.add_zero _
  have v0 : WordAt s1.data.dmem x 8 (2 ^ nl) := by
    have h1 := nwd (o := 0) hl2 (wd (y := .var 21) (by decide +kernel))
    rwa [e0] at h1
  obtain ⟨ul, bl⟩ := hm1.lo.vec hnl v0 (wd (o := 8) (y := .var 25) (by decide +kernel)) (nwd hl2 (wd (o := 16) (y := .var 22) (by decide +kernel)))
  obtain ⟨uh, bh⟩ := hm1.hi.vec (q := off x 24) hnh (nwd hh2 (wd (o := 24) (y := .var 26) (by decide +kernel))) (by rw [off_off]; exact wd (o := 32) (y := .var 27) (by decide +kernel)) (by rw [off_off]; exact nwd hh2 (wd (o := 40) (y := .var 23) (by decide +kernel)))
  have hE1 : RingEntry a.B.terms (lastRow a threads) r s1.data.dmem x := by
    refine ⟨⟨_, ul.1⟩, ⟨_, uh.1⟩, hm1.foldA.1.at, hm1.foldB.1.at, ProverAsm.Bus.X64.usizeAt_of_wordAt (nwd vx.1 (wd (o := 160) (y := .var 24) (by decide +kernel))) vx.1, ?_⟩
    have h1 := wd (o := 168) (y := .bin .shl .W64 (.lit 1) (.var 20)) (by decide +kernel)
    rw [show (Sym.bin .shl .W64 (.lit 1) (.var 20)).eval (atR9.envAt k g st.data) = BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 (a.win r)) from rfl, shl_nat 1 (by omega), Nat.one_mul] at h1
    have h2 : 2 ^ a.win r < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    exact ProverAsm.Bus.X64.usizeAt_of_wordAt (nwd h2 h1) h2
  have hrl : a.B.terms.rings.length = 1 := by rw [hrs]; rfl
  have mw : ∀ {o v : Nat}, FrWord m0 o v st.data → o + 8 ≤ frN → FrWord m0 o v s1.data := fun hw ho ↦ M1.frame.frWord hw rfl ho
  have hRb : ringsBlocks a m0 400 s1.data = Y0 ++ [(x, 176)] := by
    unfold ringsBlocks
    have e408 : BitVec.ofNat 64 (wordOf s1.data.dmem (fr m0 (400 + 8)) 8) = x := by rw [(mw w408 (by decide)).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e1 : off (fr m0 400) 8 = fr m0 (400 + 8) := (fr_off _ _).symm
    have hb : blkAt s1.data.dmem (fr m0 400) 176 = [(x, 176)] := by
      unfold blkAt
      rw [(mw w400 (by decide)).2, ite_eq_right (by decide), e1, e408]
    rw [hb, e408, hrl, List.range_one, List.flatMap_singleton, Nat.mul_zero, e0]
    unfold entryBlocks
    rw [bl, bh, hm1.foldA.2, hm1.foldB.2, hY]
    rfl
  have hX2 : ∀ b ∈ laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks), b ∈ Y0 ++ (laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks)) := fun b hb ↦ List.mem_append_right _ hb
  obtain ⟨L1, L2⟩ := lanes_keep h.lanes h.rs M1 (fun b hb ↦ hX2 b (List.mem_append_left _ hb)) (q := 400) (by decide)
  have hBs : ZeroBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp (([] ++ ringsBlocks a m0 400 s1.data) ++ laneBlocks m0 1168 s1.data) (lanesAfter keccakF1600 a threads 6).2 s1.data :=
    zero_keep h.base M1 (by rw [hRb, lanes_same M1 (q := 400) (by decide), List.nil_append]) (fun b hb ↦ hX2 b (List.mem_append_right _ hb)) (q := 400) (by decide)
  have e336 : wordOf s1.data.dmem (fr m0 1336) 8 = wordOf st.data.dmem (fr m0 1336) 8 := (M1.frame.fr (n := 8) rfl (by decide)).word
  have w336 : FrWord m0 336 1024 st.data := h.words (336, 1024) (List.mem_of_getElem? (i := 0) rfl)
  refine cont s1 ⟨⟨⟨hBs, more_keep h.more M1 (q := 400) (by decide), L1, L2, g1 .r13 rfl⟩, ⟨x, ?_, h.ptr.1, h.ptr.2, fun i r' hr' ↦ ?_⟩, ?_, mw (h.words (208, a.laneVars) (List.mem_of_getElem? (i := 1) rfl)) (by decide)⟩, ?_, ?_, mw (h.words (560, a.nTerms) (List.mem_of_getElem? (i := 2) rfl)) (by decide), ?_⟩ hl.2.2 r1
  · rw [hrl]
    exact words2 (mw w400 (by decide)) (mw w408 (by decide))
  · rw [hrs] at hr'
    match i, hr' with
    | 0, hr' =>
      obtain rfl : r = r' := by simpa using hr'
      rw [Nat.mul_zero, e0]
      exact hE1
  · rw [hsh.low]
    exact mw w336 (by decide)
  · rw [hrl]
    exact g1 .rcx rfl
  · rw [e336]
    exact mw h.row (by decide)
  · rw [hsh.low]
    exact mw (h.words (40, 10) (List.mem_of_getElem? (i := 3) rfl)) (by decide)

end

#guard_axioms point_freed
#guard_axioms entry_written

end

end ProverAsm.Whir.Rec.Zero
