module

public import ProverAsm.Whir.Rec.Zero.RingStart
import all ProverAsm.Whir.Rec.Zero.RingWalks
import ProverAsm.Whir.Rec.Zero.LayArith
public import ProverAsm.Whir.Rec.Zero.DropBlocks
public import ProverAsm.Whir.Rec.Zero.BasisJobDef
import ProverAsm.Model.Whir.StackOpen.Weight
import ProverAsm.Whir.Rec.Weights.FoldKit
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Whir.Rec.OpenFirst.Mid8
import ProverAsm.Whir.Rec.Kit.WideWalk
import ProverAsm.Heavy

/-!
# The one ring of the basis: its sizes, and the block for its point (x86-64)

`RingBase`: what the cuts between the entries' buffer and the ring's entry share. `ring_sizes`: the ring of a basis has at least ten coordinates, and its 192 terms are the last of a row. `point_alloc`: from directive 1182 to 1257:
the checks of the ring's sizes hold, and the block for the copy of its point is allocated by `malloc`.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Model.Whir.StackOpen (Ring)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The number of a ring's variables inside a lane. -/
def _root_.ProverAsm.Contract.Whir.RecArgs.win (a : RecArgs) (r : Ring) : Nat := min r.point.length a.B.terms.laneVars

/-- **What the cuts share while the ring's entry is made**: the lanes at word 1168, the sizes of the lift, the entries' buffer `x`, the loop's words; the ring is at `rp`. `X` are the cut's other blocks. -/
structure RingBase [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 : MachineData) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (pb : PsBufs) (sp : Sponge)
    (threads : Nat) (r : Ring) (x rp : BitVec 64) (X : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  base : ZeroBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp (X ++ laneBlocks m0 1168 m) (lanesAfter keccakF1600 a threads 6).2 m
  more : ∀ w ∈ zeroWords2 a tb, FrWord m0 w.1 w.2 m
  lanes : LanesAt a m0 1168 (lanesAfter keccakF1600 a threads 6).1 m
  rs : ∃ p, VecEAt m.dmem (fr m0 688) p (lanesAfter keccakF1600 a threads 6).1.rs ∧ FrWord m0 688 6 m
  words : ∀ w ∈ [(336, 1024), (208, a.laneVars), (560, a.nTerms), (40, 10), (400, 1), (408, x.toNat), (16, 0), (48, (off rp 112).toNat), (224, 1), (1272, rp.toNat)], FrWord m0 w.1 w.2 m
  row : FrWord m0 280 (wordOf m.dmem (fr m0 1336) 8) m
  ptr : x ≠ 0 ∧ x.toNat % 8 = 0
  r13 : reg m .r13 = BitVec.ofNat 64 (a.win r)
  r14 : reg m .r14 = x

/-- The words that `RingBase` names. -/
def ringClear (L : List (Nat × Nat)) : Bool := liftClear 400 L && [560, 40, 400, 408, 16, 48, 224, 280].all fun o ↦ clear L o

end

public section

/-- **The sizes of the one ring.** -/
theorem ring_sizes {a : RecArgs} (h : RecShape a) : ∃ r, a.B.terms.rings = [r] ∧ 10 ≤ r.point.length ∧ r.first + 192 = a.nTerms := by
  obtain ⟨ht, layout, point, rest, ⟨lambdas, weights, hB, hlam, hw, hwp⟩, hp, -⟩ := h
  have hlam' : lambdas.length = (rest.map (ProverAsm.Model.Whir.StackOpen.toPoint a.μ)).length := by rw [hlam, List.length_map]
  have s4 := initialBasis_rings a.stack.toArray a.μ (a.μ - 6) (rest.map (ProverAsm.Model.Whir.StackOpen.toPoint a.μ)) lambdas (ProverAsm.Model.Whir.StackOpen.ringOffset a.μ layout) weights (Nat.sub_le _ _) hlam'
  rw [← hB] at s4
  obtain ⟨r, hr, -, -, h4⟩ := ht.ring
  have hl : weights.length = 1 := by
    have := congrArg List.length s4
    rw [hr, List.length_map, List.length_range] at this
    exact this.symm
  obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hl
  refine ⟨r, hr, ?_, ?_⟩
  · rw [hr] at s4
    have e : r.point = w.point := by
      have h1 := congrArg (fun l : List Ring ↦ (l.getD 0 default).point) s4
      exact h1
    rw [e, hwp w (List.mem_singleton_self _)]
    exact hp
  · show r.first + 192 = a.B.terms.nTerms
    unfold ProverAsm.Model.Whir.StackOpen.Terms.nTerms
    rw [hr, h4]
    rfl

/-- A word of the frame at another place. -/
theorem word_move {m0 m m' : MachineData} {o o' v : Nat} (h : FrWord m0 o v m) (hm : Moves m.dmem m'.dmem (fr m0 o) (fr m0 o') 8) : FrWord m0 o' v m' :=
  ⟨fun i hi ↦ by rw [hm i hi]; exact h.1 i hi, hm.word.trans h.2⟩

theorem sub_nat64 {x y : Nat} (h : y ≤ x) : BinOp.apply .sub .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x - y) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Nat.add_sub_cancel, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

/-- The smaller of a lane's variables and the point's, as the code takes it. -/
theorem win_eval {v n : Nat} (hv : v < 2 ^ 64) (hn : n < 2 ^ 64) : (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 n) = true then BitVec.ofNat 64 v else BitVec.ofNat 64 n) = BitVec.ofNat 64 (min n v) := by
  rw [ult_nat64 hv hn]
  by_cases h : v < n
  · rw [decide_eq_true h, ite_eq_left rfl, Nat.min_eq_right (by omega)]
  · rw [decide_eq_false h, ite_eq_right (by decide), Nat.min_eq_left (by omega)]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ2 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m m' mA : MachineData} {lines l2 : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {k threads : Nat} {st s0 : MachineState} {R : MachineState → Prop} {X X' own2 own' : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} {r : Ring} {x rp : BitVec 64}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Ring'" => RingBase rt S σ T pool wp tb cell sc a m0

/-- **From a cut to the next.** -/
theorem RingBase.keep (h : Ring' σ' lines pb sp threads r x rp X m) (hM : Mid rt S σ T pool wp tb cell sc taken a.ps m0 m.dmem own2 recFrame σ2 l2 own' L m') (how : own' = X' ++ laneBlocks m0 1168 m ++ (stayBlocks a m0.dmem ++ pb.blocks))
    (h2 : ∀ b ∈ laneBlocks m0 1168 m ++ (stayBlocks a m0.dmem ++ pb.blocks), b ∈ own2) (hc : ringClear L = true) (r13 : reg m' .r13 = reg m .r13) (r14 : reg m' .r14 = reg m .r14) : Ring' σ2 l2 pb sp threads r x rp X' m' := by
  unfold ringClear at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨hc, hc2⟩ := hc
  have c2 := List.all_eq_true.mp hc2
  obtain ⟨c1, -, c3, -⟩ := liftClear_parts hc
  obtain ⟨g1, g2⟩ := lanes_keep h.lanes h.rs hM (fun b hb ↦ h2 b (List.mem_append_left _ hb)) hc
  have e : wordOf m'.dmem (fr m0 1336) 8 = wordOf m.dmem (fr m0 1336) 8 := (hM.frame.fr (n := 8) (clear_sub c3 (by decide) (by decide)) (by decide)).word
  refine ⟨zero_keep h.base hM (by rw [how, lanes_same hM hc]) (fun b hb ↦ h2 b (List.mem_append_right _ hb)) hc, more_keep h.more hM hc, g1, g2, fun w hw ↦ hM.frame.frWord (h.words w hw) ?_ ?_, by rw [e]; exact hM.frame.frWord h.row (c2 _ (by decide)) (by decide), h.ptr, r13.trans h.r13,
    r14.trans h.r14⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c1 336 (by decide)
    · exact c1 208 (by decide)
    · exact c2 560 (by decide)
    · exact c2 40 (by decide)
    · exact c2 400 (by decide)
    · exact c2 408 (by decide)
    · exact c2 16 (by decide)
    · exact c2 48 (by decide)
    · exact c2 224 (by decide)
    · exact clear_sub (o' := 1272) c3 (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> decide

/-- **The lanes at their new place.** -/
theorem lanes_at (h : LanesBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads 6 2176 [] mA) (hM : Mid rt S σ T pool wp tb cell sc taken a.ps m0 mA.dmem own2 recFrame σ2 l2 own' L m') (mv : Moves mA.dmem m'.dmem (fr m0 2176) (fr m0 1168) 248)
    (h2 : ∀ b ∈ laneBlocks m0 2176 mA, b ∈ own2) (hc : clear L 688 24 = true) :
    LanesAt a m0 1168 (lanesAfter keccakF1600 a threads 6).1 m' ∧ (∃ p, VecEAt m'.dmem (fr m0 688) p (lanesAfter keccakF1600 a threads 6).1.rs ∧ FrWord m0 688 6 m') ∧ laneBlocks m0 1168 m' = laneBlocks m0 2176 mA := by
  have sub : ∀ {o n : Nat}, o + n ≤ 248 → Moves mA.dmem m'.dmem (fr m0 (2176 + o)) (fr m0 (1168 + o)) n := fun {o n} ho ↦ by rw [fr_off, fr_off]; exact mv.sub ho
  have mem : ∀ {o : Nat}, o = 2176 + 160 ∨ o = 2176 + 184 ∨ o = 2176 + 208 ∨ o = 688 → ∀ b ∈ blkAt mA.dmem (fr m0 o) 24, b ∈ own2 := fun ho b hb ↦ h2 b (by
    simp only [laneBlocks, List.mem_append]
    rcases ho with rfl | rfl | rfl | rfl
    · exact .inl (.inl (.inl hb))
    · exact .inl (.inl (.inr hb))
    · exact .inl (.inr hb)
    · exact .inr hb)
  have vec : ∀ {o : Nat} {xs : List E}, o + 24 ≤ 248 → (∀ b ∈ blkAt mA.dmem (fr m0 (2176 + o)) 24, b ∈ own2) → (∃ p, VecEAt mA.dmem (fr m0 (2176 + o)) p xs) → ∃ p, VecEAt m'.dmem (fr m0 (1168 + o)) p xs := fun {o xs} ho hb ⟨p, hv, he⟩ ↦ by
    obtain ⟨cap, v0, v8, v16, v1, v2, v3, v4⟩ := id hv
    refine ⟨p, (sub ho).vec hv, (Eqs.ofOwn hM.same ?_).es he⟩
    by_cases h0 : cap = 0
    · exact .inl (by omega)
    · refine .inr ⟨(p, 24 * cap), hb _ ?_, rfl, Nat.mul_le_mul_left _ v1⟩
      unfold blkAt
      rw [usize_word v0, ite_eq_right h0, usize_word v8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact List.mem_singleton_self _
  have wrd : ∀ {o v : Nat}, o + 8 ≤ 248 → FrWord m0 (2176 + o) v mA → FrWord m0 (1168 + o) v m' := fun ho hw ↦ word_move hw (sub ho)
  obtain ⟨p, hv, hw⟩ := h.rs
  refine ⟨⟨fun i hi ↦ (sub (o := 0) (n := 24) (by decide) i hi).trans (h.lanes.stack i hi), fun i hi ↦ (sub (o := 24) (n := 136) (by decide) i hi).trans (h.lanes.terms i hi), vec (o := 160) (by decide) (mem (.inl rfl)) h.lanes.rowsA,
    vec (o := 184) (by decide) (mem (.inr (.inl rfl))) h.lanes.rowsP, vec (o := 208) (by decide) (mem (.inr (.inr (.inl rfl)))) h.lanes.rs, wrd (o := 232) (by decide) h.lanes.block, wrd (o := 240) (by decide) h.lanes.nTerms⟩, ?_, ?_⟩
  · exact (vec_keep hM ⟨p, hv⟩ hc (by decide) (mem (.inr (.inr (.inr rfl))))).imp fun p h ↦ ⟨h, hM.frame.frWord hw (clear_sub hc (by decide) (by decide)) (by decide)⟩
  · unfold laneBlocks
    rw [blkAt_moves (sub (o := 160) (by decide)), blkAt_moves (sub (o := 184) (by decide)), blkAt_moves (sub (o := 208) (by decide)), frBlk_same hM.frame hc (by decide)]

/-- **What the point's copy reads**: the ring at `rp` in a cut's memory. -/
theorem ring_at {d : DataMem} (hT : TermsH (stayBlocks a m0.dmem) d (fr m0 1192) a.B.terms) (hr : a.B.terms.rings = [r]) : RingH (stayBlocks a m0.dmem) d (pw d (fr m0 1264)) r ∧ Held (stayBlocks a m0.dmem) (pw d (fr m0 1264)) 120 := by
  have h := hT.rings
  rw [hr, ← fr_off] at h
  have h1 := h.1.2.2.2.2.2.2 0 Nat.one_pos
  have e : off (pw d (fr m0 1264)) (120 * 0) = pw d (fr m0 1264) := BitVec.add_zero _
  rw [show (1192 : Nat) + 72 = 1264 from rfl, e] at h1
  exact ⟨h1, h.2⟩

/-- **From directive 1182 to 1257**: the sizes are checked, the block for the point is allocated, at `pt`. -/
theorem point_alloc (hp : Placed recCode k) (hmal : MallocSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hrs : a.B.terms.rings = [r]) (h10 : 10 ≤ r.point.length) (hfi : r.first + 192 = a.nTerms) (h : LanesBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads 6 2176 [] mA)
    (hM : Mid rt S σ T pool wp tb cell sc taken a.ps m0 mA.dmem (laneBlocks m0 2176 mA ++ (stayBlocks a m0.dmem ++ pb.blocks)) recFrame σ2 lines ((x, 176) :: (laneBlocks m0 2176 mA ++ (stayBlocks a m0.dmem ++ pb.blocks))) (frOf ((0, 0, 8) :: limR0)) st.data)
    (mv : Moves mA.dmem st.data.dmem (fr m0 2176) (fr m0 1168) 248) (hws : FrWord m0 224 1 st.data ∧ FrWord m0 336 1024 st.data ∧ FrWord m0 280 (wordOf st.data.dmem (fr m0 1336) 8) st.data ∧ FrWord m0 560 a.nTerms st.data)
    (rax : reg st.data .rax = x) (x0 : x ≠ 0) (x8 : x.toNat % 8 = 0) (rbp : reg st.data .rbp = BitVec.ofNat 64 (wordOf mA.dmem (fr m0 2280) 8)) (r12 : reg st.data .r12 = BitVec.ofNat 64 10) (hpc : st.pc = Host.addrOf (k + 1182)) (hr : Reaches s0 st)
    (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ3 rp pt, Ring' σ3 lines pb sp threads r x rp [(pt, 24 * a.win r), (x, 176)] st'.data → pt ≠ 0 → pt.toNat % 8 = 0 → rp = pw st'.data.dmem (fr m0 1264) → reg st'.data .rax = pt → reg st'.data .rbx = BitVec.ofNat 64 r.first →
      reg st'.data .rbp = pw st'.data.dmem (off rp 80) → reg st'.data .r15 = BitVec.ofNat 64 (24 * a.win r) → st'.pc = Host.addrOf (k + 1257) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf' : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have Z := zero_sizes hE threads
  obtain ⟨z1, z2, -⟩ := Z.mu
  have hk := hM.kept
  have hw10 : 10 ≤ a.win r := by unfold RecArgs.win; rw [Z.terms.1]; omega
  have hw24 : a.win r ≤ 24 := by unfold RecArgs.win; rw [Z.terms.1]; omega
  have hsO : ∀ b ∈ stayBlocks a m0.dmem, b ∈ laneBlocks m0 2176 mA ++ (stayBlocks a m0.dmem ++ pb.blocks) := fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)
  have hTA := terms_now hE h.base h.lanes.terms
  have mvT : Moves mA.dmem st.data.dmem (fr m0 2200) (fr m0 1192) 136 := by rw [show (2200 : Nat) = 2176 + 24 from rfl, show (1192 : Nat) = 1168 + 24 from rfl, fr_off, fr_off]; exact mv.sub (by decide)
  have hT : TermsH (stayBlocks a m0.dmem) st.data.dmem (fr m0 1192) a.B.terms := hTA.move (hM.same.sub hsO) mvT
  obtain ⟨rp, erp⟩ : ∃ rp, rp = pw st.data.dmem (fr m0 1264) := ⟨_, rfl⟩
  obtain ⟨hRg, hRh⟩ := ring_at hT hrs
  rw [← erp] at hRg hRh
  have rbp' : reg st.data .rbp = rp := by
    have e : wordOf st.data.dmem (fr m0 1272) 8 = wordOf mA.dmem (fr m0 2280) 8 := by
      have := (mv.sub (o := 104) (k := 8) (by decide)).word
      rwa [← fr_off, ← fr_off] at this
    rw [rbp, erp, pw, ← fr_off, e]
  have w1272 : FrWord m0 1272 rp.toNat st.data := by
    have h1 := frame_self H hAr hk (by omega) (o := 1272) (by decide)
    rw [erp, pw, ← fr_off]
    exact h1
  -- The ring's words.
  obtain ⟨⟨⟨⟨cap, v0, hcap, hc63⟩, v8, v16, -⟩, -⟩, vx, vf⟩ := hRg
  rw [off_off] at v8 v16
  have hlen63 : r.point.length < 2 ^ 63 := by omega
  have hT64 : a.nTerms < 2 ^ 64 := by rw [← hws.2.2.2.2]; exact wordOf_lt _ _
  obtain ⟨b, hb, eb, hb120⟩ : ∃ b ∈ stayBlocks a m0.dmem, b.1 = rp ∧ 120 ≤ b.2 := by
    rcases hRh with h | ⟨b, hb, h1, h2⟩
    · exact absurd h (by decide)
    · exact ⟨b, hb, h1, h2⟩
  have hbo : b ∈ (x, 176) :: (laneBlocks m0 2176 mA ++ (stayBlocks a m0.dmem ++ pb.blocks)) := List.mem_cons_of_mem _ (hsO b hb)
  have e0 : off b.1 0 = rp := (BitVec.add_zero b.1).trans eb
  have hEr : Extra S m0 st.data [(rp, 120)] := by
    have := extra_one H hk hbo (o := 0) (n := 120) (by decide) (by omega)
    rwa [e0] at this
  obtain ⟨hEg, hgw⟩ := got_region H hk (l := "malloc") (by decide)
  have hEx : Extra S m0 st.data [(rp, 120), (gotAddr "malloc", 8)] := hEr.cons hEg fun r' hr' ↦ by
    obtain rfl := List.mem_singleton.mp hr'
    refine Fragment.apart_of_disjoint (show 0 < 120 by decide) (show 0 < 8 by decide) (hEr.map _ List.mem_cons_self).2.1 (hEg.map _ List.mem_cons_self).2.1 fun q h1 h2 ↦ ?_
    obtain ⟨i, hi, e⟩ := ProverAsm.Commit.X64.InRange.exists h2
    have hq : InRange b.1 b.2 q := by rw [eb]; exact Nat.lt_of_lt_of_le h1 hb120
    exact (hk.mine H (by omega) (.inr (.inr ⟨b, hbo, hq⟩))).2.2.1 "malloc" (by decide) i hi e
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [rp, gotAddr "malloc", x, BitVec.ofNat 64 1, pw st.data.dmem (off rp 80), BitVec.ofNat 64 r.point.length, BitVec.ofNat 64 r.xOffset, BitVec.ofNat 64 a.laneVars, BitVec.ofNat 64 a.nTerms, BitVec.ofNat 64 10, BitVec.ofNat 64 r.first]
  have hA : WideAt m0 recFrame [(rp, 120), (gotAddr "malloc", 8)] atR1 g := rfl
  have nw : ∀ {o n : Nat}, n < 2 ^ 64 → FrWord m0 o n st.data → FrWord m0 o (BitVec.ofNat 64 n).toNat st.data := fun hn hw ↦ by rwa [nat64 hn]
  have rw1 : ∀ {o n : Nat}, UsizeAt st.data.dmem (off rp o) n → WordAt st.data.dmem (rp + BitVec.ofNat 64 o) 8 (BitVec.ofNat 64 n).toNat := fun {o n} h ↦ by
    have hn : n < 2 ^ 64 := h.1
    rw [nat64 hn]
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt h
  have w1312 : FrWord m0 1312 a.laneVars st.data := by
    have h1 := ProverAsm.Bus.X64.wordAt_of_usizeAt hT.lane
    rw [← fr_off, Z.terms.1] at h1
    exact h1
  have ewin : (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 a.laneVars) (BitVec.ofNat 64 r.point.length) = true then BitVec.ofNat 64 a.laneVars else BitVec.ofNat 64 r.point.length) = BitVec.ofNat 64 (a.win r) := by
    rw [win_eval (by omega) (by omega)]
    unfold RecArgs.win
    rw [Z.terms.1]
  have esub : BinOp.apply .sub .W64 (BitVec.ofNat 64 a.nTerms) (BitVec.ofNat 64 r.first) = BitVec.ofNat 64 192 := by
    rw [sub_nat64 (by omega), show a.nTerms - r.first = 192 by omega]
  have ebytes := (congrArg (fun z ↦ BinOp.apply .add .W64 (BinOp.apply .mul .W64 z (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 z (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2))) ewin).trans (bytes24 _)
  have b1 : (atR1.envAt k g st.data).base 1 = rp := wide_base' (i := 0) hA rfl
  refine seg_walk H hS hp hk wR1 hA hEx hpc (fun q hq ↦ ?_) (fun w' hw' ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, trivial, trivial, trivial, rfl, trivial, trivial⟩ hr ⟨fun s1 hl _ ↦ ?_, fun s1 hl _ ↦ ?_, fun s1 hl _ ↦ ?_, fun s1 hl _ ↦ ?_, fun s1 hl r1 ↦ ?_, fun s1 hl _ ↦ ?_, trivial⟩
  · simp only [atR1, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rax)
    · refine .inr (.inr (rbp'.trans ?_))
      show _ = (atR1.envAt k g st.data).base 1 + BitVec.ofInt 64 0
      rw [b1, ofInt0]
    · exact .inr (.inr r12)
  · simp only [atR1, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, hws.1⟩⟩
    · refine ⟨rfl, .inr ⟨0, _, rfl, rfl, ?_⟩⟩
      have h1 := rw1 v8
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1
    · exact ⟨rfl, .inr ⟨0, _, rfl, rfl, rw1 v16⟩⟩
    · exact ⟨rfl, .inr ⟨0, _, rfl, rfl, rw1 vx⟩⟩
    · exact ⟨rfl, .inr ⟨0, _, rfl, rfl, rw1 vf⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, nw (by omega) w1312⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, nw hT64 hws.2.2.2⟩⟩
    · exact ⟨rfl, .inr ⟨1, _, rfl, rfl, hgw⟩⟩
  · obtain rfl := List.mem_singleton.mp hq
    exact ⟨1, _, rfl, rfl, rfl⟩
  · exact absurd (show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = true from hl.2.1.1) (by decide)
  · have h1 : CmpOp.apply .ult .W64 (BitVec.ofNat 64 a.nTerms) (BitVec.ofNat 64 r.first) = true := hl.2.1.1
    rw [ult_nat64 hT64 (by omega), decide_eq_true_eq] at h1
    omega
  · refine absurd ((?_ : _ = false).symm.trans hl.2.1.1) (by decide)
    exact (congrArg (fun z ↦ CmpOp.apply .ult .W64 z (BitVec.ofNat 64 192)) esub).trans (by decide)
  · refine absurd ((?_ : _ = false).symm.trans hl.2.1.1) (by decide)
    refine (congrArg (fun z ↦ CmpOp.apply .eq .W64 (BinOp.apply .and .W64 z z) (BitVec.ofNat 64 0)) ewin).trans ?_
    rw [and_self64, eq_nat64 (by omega) (by decide), decide_eq_false_iff_not]
    omega
  swap
  · have h1 : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0)) = false := hl.2.1.1
    rw [and_self64, Bool.not_eq_false'] at h1
    exact absurd ((is_eq h1).mpr rfl) x0
  have sub1 : ∀ b ∈ laneBlocks m0 2176 mA ++ (stayBlocks a m0.dmem ++ pb.blocks), b ∈ (x, 176) :: (laneBlocks m0 2176 mA ++ (stayBlocks a m0.dmem ++ pb.blocks)) := fun b hb ↦ List.mem_cons_of_mem _ hb
  obtain ⟨M1, w1, g1, -⟩ := seg_leaf H hAr hS hk hA hEx sub1 hl (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8), (0, 24, 32), (0, 48, 64), (0, 216, 224), (0, 408, 424)]) rfl (by omega) (by decide +kernel) fun q hq ↦ .inl (by revert q; decide)
  refine malloc_mid hmal H hAr hSr (i := 1256) (by heavy_decide) ((Mid.start M1.kept).less sub1) hl.2.2.1 hl.2.2.2 r1 (n := 24 * a.win r) (by omega) (by rw [(g1 .rdi rfl).trans ebytes, nat64 (by omega)])
    (fun s2 σ3 M2 p2 a2 k2 r2 stop2 ↦ ?_) fun s2 σ3 M2 p2 a2 al2 no2 k2 r2 ↦ ?_
  · -- The allocation was refused.
    obtain ⟨hE2, hg2⟩ := got_region H M2.kept (l := "memcpy") (by decide)
    let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gotAddr "memcpy", 0, reg s2.data .rbp, reg s2.data .r15]
    have hA2 : WideAt m0 recFrame [(gotAddr "memcpy", 8)] atR2 g2 := rfl
    refine seg_walk H hS hp M2.kept wR2 hA2 hE2 p2 (fun q hq ↦ ?_) (fun w' hw' ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, rfl, trivial⟩ (.refl _) ⟨fun s3 hl3 r3 ↦ ?_, fun s3 hl3 _ ↦ ?_, trivial⟩
    · simp only [atR2, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr a2)
      · exact .inr (.inr rfl)
      · exact .inr (.inr rfl)
    · obtain rfl := List.mem_singleton.mp hw'
      exact ⟨rfl, .inr ⟨0, _, rfl, rfl, hg2⟩⟩
    · obtain rfl := List.mem_singleton.mp hq
      exact ⟨0, _, rfl, rfl, rfl⟩
    · obtain ⟨M3, -, -, -⟩ := seg_leaf H hAr hS M2.kept hA2 hE2 (fun _ hb ↦ hb) hl3 (f' := recFrame) (o := 8) (lim := []) rfl (by omega) (by decide +kernel) fun q hq ↦ absurd hq List.not_mem_nil
      exact refused_walk H hS hp M3.kept wRE2 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl hl3.2.2 r3 fun st' h1 h2 ↦ stop st' (stop2 st' h1 h2)
    · exact absurd (show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (0 : BitVec 64) 0) (BitVec.ofNat 64 0) = false from hl3.2.1.1) (by decide)
  have f14 := M1.trans_keep M2
  have M := hM.trans_keep f14
  have mvS : Moves mA.dmem s2.data.dmem (fr m0 2176) (fr m0 1168) 248 := fun i hi ↦ (f14.frame.fr (n := 248) (by decide) (by decide) i hi).trans (mv i hi)
  obtain ⟨L1, L2, L3⟩ := lanes_at h M mvS (fun b hb ↦ List.mem_append_left _ hb) (by decide)
  have mw : ∀ {o x : Nat}, FrWord m0 o x s1.data → o + 8 ≤ frN → FrWord m0 o x s2.data := fun hw ho ↦ M2.frame.frWord hw rfl ho
  have nw1 : ∀ {o n : Nat}, n < 2 ^ 64 → FrWord m0 o (BitVec.ofNat 64 n).toNat s1.data → o + 8 ≤ frN → FrWord m0 o n s2.data := fun hn hw ho ↦ mw (by rwa [nat64 hn] at hw) ho
  have e1264 : pw s2.data.dmem (fr m0 1264) = rp := by
    rw [erp, pw, pw, ← fr_off, ((f14.frame.fr (o := 1272) (n := 8) (by decide) (by decide)).word)]
  have e1336 : wordOf s2.data.dmem (fr m0 1336) 8 = wordOf st.data.dmem (fr m0 1336) 8 := (f14.frame.fr (n := 8) (by decide) (by decide)).word
  have e88 : pw s2.data.dmem (off rp 80) = pw st.data.dmem (off rp 80) := by
    have h1 := (Eqs.ofOwn (f14.same.sub hsO) hRh).sub (o := 88) (k := 8) (by decide)
    rw [pw, pw, off_off, h1.word]
  refine cont s2 σ3 rp (reg s2.data .rax) ⟨zero_keep0 h.base M (by rw [L3]; exact app_two _ _ _ _) (fun b hb ↦ List.mem_append_right _ hb) (by decide +kernel), more_keep0 h.more M (by decide +kernel), L1, L2, fun w hw ↦ ?_, ?_, ⟨x0, x8⟩, (k2 .r13 rfl).trans ((g1 .r13 rfl).trans ewin),
    (k2 .r14 rfl).trans (g1 .r14 rfl)⟩ a2 al2 e1264.symm rfl ((k2 .rbx rfl).trans (g1 .rbx rfl)) (by rw [e88]; exact (k2 .rbp rfl).trans (g1 .rbp rfl)) ((k2 .r15 rfl).trans ((g1 .r15 rfl).trans ebytes)) p2 r2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact f14.word (o := 336) hws.2.1 (by decide) (by decide)
    · exact nw1 (o := 208) (by omega) (w1 (o := 208) (v := .var 25) (by decide +kernel)) (by decide)
    · exact f14.word (o := 560) hws.2.2.2 (by decide) (by decide)
    · exact nw1 (o := 40) (by decide) (w1 (o := 40) (v := .var 27) (by decide +kernel)) (by decide)
    · exact nw1 (o := 400) (by decide) (w1 (o := 400) (v := .var 21) (by decide +kernel)) (by decide)
    · exact mw (o := 408) (w1 (o := 408) (v := .var 20) (by decide +kernel)) (by decide)
    · exact nw1 (o := 16) (by decide) (w1 (o := 16) (v := .lit 0) (by decide +kernel)) (by decide)
    · have h1 := w1 (o := 48) (v := .ptr 1 112) (by decide +kernel)
      rw [show (Sym.ptr 1 112).eval (atR1.envAt k g st.data) = off rp 112 from congrArg (· + BitVec.ofInt 64 112) b1] at h1
      exact mw (o := 48) h1 (by decide)
    · exact f14.word (o := 224) hws.1 (by decide) (by decide)
    · exact f14.word (o := 1272) w1272 (by decide) (by decide)
  · rw [e1336]
    exact f14.word hws.2.2.1 (by decide) (by decide)

end

#guard_axioms ring_sizes
#guard_axioms RingBase.keep
#guard_axioms lanes_at
#guard_axioms point_alloc

end

end ProverAsm.Whir.Rec.Zero
