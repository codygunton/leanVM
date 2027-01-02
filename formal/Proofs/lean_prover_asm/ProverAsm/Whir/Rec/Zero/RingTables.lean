module

public import ProverAsm.Whir.Rec.Zero.RingCopies
public import ProverAsm.Whir.Rec.Zero.RingCalls
import all ProverAsm.Whir.Rec.Zero.RingWalks
import ProverAsm.Whir.Rec.Zero.LayArith
import ProverAsm.Whir.Rec.Weights.FoldKit
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Whir.Rec.OpenFirst.Mid8
import ProverAsm.Whir.Rec.Kit.WideWalk
import ProverAsm.Heavy

/-!
# A ring's tables are made (x86-64)

`table_lo`, `table_hi`: from directive 1277 to 1298: the two factors of `eq` of the ring's point. `fold_a`, `fold_b`: from 1298 to 1314: the tables of its weights.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Model.Whir.StackOpen (Ring)
open ProverX64V3Clmul.Mle.EqTabSer (EqTableSerialSpec)
open ProverX64V3Clmul.BitFold (chunkCounts newStack newLabel)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The table `xs` at `p`, in the held block of its size. -/
structure TabAt (d : DataMem) (p : BitVec 64) (xs : List E) : Prop where
  ptr : p ≠ 0 ∧ p.toNat % 8 = 0
  wrap : NoWrap p (24 * xs.length)
  at_ : ∀ i (h : i < xs.length), EAt d (off p (24 * i)) xs[i]

/-- The two parts of the ring's point inside a lane. -/
def _root_.ProverAsm.Contract.Whir.RecArgs.loPart (a : RecArgs) (r : Ring) : List E := (r.point.take (a.win r)).take (lowHalf (a.win r))
def _root_.ProverAsm.Contract.Whir.RecArgs.hiPart (a : RecArgs) (r : Ring) : List E := (r.point.take (a.win r)).drop (lowHalf (a.win r))

/-- **What the copies hold**: the point at `pt`, the weights in the frame. -/
structure Copied (a : RecArgs) (m0 : MachineData) (threads : Nat) (r : Ring) (pt : BitVec 64) (X : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  held : (pt, 24 * a.win r) ∈ X
  point : PointAt a r m.dmem pt
  rowA : EsAt m.dmem (fr m0 3160) (a.foldA threads r).toList
  rowB : EsAt m.dmem (fr m0 6232) (a.foldB threads r).toList

/-- The block of a table of `2 ^ n` elements. -/
abbrev tabBlock (p : BitVec 64) (n : Nat) : BitVec 64 × Nat := (p, 24 * 2 ^ n)

/-- The table of `eq` of the `n` points `z`, at `p`, in a block of `X`. -/
structure TabHeld (X : List (BitVec 64 × Nat)) (p : BitVec 64) (n : Nat) (z : List E) (d : DataMem) : Prop where
  held : tabBlock p n ∈ X
  len : z.length = n
  tab : TabAt d p (eqTable z).toList

/-- The three words of the table's `Vec`. -/
abbrev tabWords (p : BitVec 64) (n : Nat) : List Nat := [2 ^ n, p.toNat, 2 ^ n]

/-- The two blocks of the tables of `8 nc` weights. -/
abbrev foldPair (t N : BitVec 64) (nc : Nat) : List (BitVec 64 × Nat) := [(N, 64 * (24 * nc)), (t, 24 * 259 * nc)]

end

public section

theorem app_grow {α : Type} (A B C D : List α) : A ++ (B ++ C ++ D) = (A ++ B) ++ C ++ D := by simp only [List.append_assoc]
theorem mem_left {α : Type} {b : α} {A B C : List α} (h : b ∈ A) : b ∈ A ++ B ++ C := List.mem_append_left _ (List.mem_append_left _ h)
theorem mem_right {α : Type} {b : α} {A B C : List α} (h : b ∈ B ++ C) : b ∈ A ++ B ++ C := by rw [List.append_assoc]; exact List.mem_append_right _ h

/-- The lower part's length, as the code takes it. -/
theorem half_eval : ∀ v < 25, (if (!CmpOp.apply .ult .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 1)) (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 4) = true then BitVec.ofNat 64 v else BitVec.ofNat 64 4) &&
    !CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 1)) (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 4) = true then BitVec.ofNat 64 v else BitVec.ofNat 64 4)) = true
    then BinOp.apply .shr .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 1) else (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 4) = true then BitVec.ofNat 64 v else BitVec.ofNat 64 4)) = BitVec.ofNat 64 (lowHalf v) := by decide +kernel

theorem TabAt.keep {d d' : DataMem} {p : BitVec 64} {n : Nat} {xs : List E} (h : TabAt d p xs) (hs : Eqs d d' p n) (hn : 24 * xs.length ≤ n) : TabAt d' p xs :=
  ⟨h.ptr, h.wrap, fun i hi ↦ (hs.sub (o := 24 * i) (k := 24) (by omega)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) (h.at_ i hi)⟩

theorem tab_of {d : DataMem} {a p : BitVec 64} {xs : List E} (h : VecOfAt d a p 24 8 (EAt d) xs) : TabAt d p xs := ⟨⟨h.2.2.2.1, h.2.2.2.2.1⟩, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- **The sizes of the two parts.** -/
theorem parts_len {a : RecArgs} {r : Ring} (h1 : 10 ≤ a.win r) (h2 : a.win r ≤ 24) (h3 : a.win r ≤ r.point.length) :
    5 ≤ lowHalf (a.win r) ∧ lowHalf (a.win r) < a.win r ∧ (a.loPart r).length = lowHalf (a.win r) ∧ (a.hiPart r).length = a.win r - lowHalf (a.win r) := by
  have h4 : 5 ≤ lowHalf (a.win r) ∧ lowHalf (a.win r) < a.win r := by unfold lowHalf; omega
  refine ⟨h4.1, h4.2, ?_, ?_⟩
  · unfold RecArgs.loPart
    rw [List.length_take, List.length_take]
    omega
  · unfold RecArgs.hiPart
    rw [List.length_drop, List.length_take]
    omega

section
variable [Host] {rt : Runtime} {S Sr Se : Nat} {σ σ' σ2 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m m' : MachineData} {lines l2 : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {k kb threads : Nat} {st s0 : MachineState} {R : MachineState → Prop} {X new own' : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} {r : Ring} {x rp pt : BitVec 64}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Ring'" => RingBase rt S σ T pool wp tb cell sc a m0
local notation "All" => X ++ laneBlocks m0 1168 m ++ (stayBlocks a m0.dmem ++ pb.blocks)

/-- **From a cut to the next**, with new blocks held. -/
theorem RingBase.grow (h : Ring' σ' lines pb sp threads r x rp X m) (hM : Mid rt S σ T pool wp tb cell sc taken a.ps m0 m.dmem (All) recFrame σ2 l2 (new ++ (All)) L m')
    (hc : ringClear L = true) (r13 : reg m' .r13 = reg m .r13) (r14 : reg m' .r14 = reg m .r14) : Ring' σ2 l2 pb sp threads r x rp (new ++ X) m' :=
  h.keep hM (app_grow _ _ _ _) (fun _ hb ↦ mem_right hb) hc r13 r14

omit [Host] in
theorem own_eqs {d d' : DataMem} {Y : List (BitVec 64 × Nat)} (hs : OwnSame Y d d') {b : BitVec 64 × Nat} (hb : b ∈ Y) : Eqs d d' b.1 b.2 := Eqs.ofOwn hs (.inr ⟨b, hb, rfl, Nat.le_refl _⟩)

theorem size_a (h : r.first + 192 = a.nTerms) (hr : (lastRow a threads).size = a.nTerms) : (a.foldA threads r).size = 8 * 16 ∧ (a.foldB threads r).size = 8 * 8 := by
  unfold RecArgs.foldA RecArgs.foldB
  rw [Array.size_extract, Array.size_extract]
  omega

theorem Copied.keep (h : Copied a m0 threads r pt X m) (hs : (a.foldA threads r).size = 8 * 16 ∧ (a.foldB threads r).size = 8 * 8) (hM : Mid rt S σ T pool wp tb cell sc taken a.ps m0 m.dmem (All) recFrame σ2 l2 own' L m')
    (hc : clear L 3160 4608 = true) : Copied a m0 threads r pt (new ++ X) m' := by
  refine ⟨List.mem_append_right _ h.held, fun i hi ↦ ?_, ?_, ?_⟩
  · have hi' := hi
    rw [List.length_take] at hi'
    exact ((own_eqs hM.same (mem_left h.held)).sub (o := 24 * i) (k := 24) (by show 24 * i + 24 ≤ 24 * a.win r; omega)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) (h.point i hi)
  · refine Eqs.es (hM.frame.fr (clear_sub hc (by decide) ?_) ?_) h.rowA <;> rw [Array.length_toList, hs.1] <;> decide
  · refine Eqs.es (hM.frame.fr (clear_sub hc (by decide) ?_) ?_) h.rowB <;> rw [Array.length_toList, hs.2]
    decide

omit [Host] in
theorem words_stay {vs : List Nat} {o : Nat} {F : Nat} (h : FrWords m0 o vs m) (hf : FrSame m0 recFrame F L m.dmem m'.dmem) (hc : clear L o (8 * vs.length) = true) (ho : o + 8 * vs.length ≤ F) : FrWords m0 o vs m' := fun i hi ↦
  hf.frWord (h i hi) (clear_sub hc (by omega) (by omega)) (by omega)

omit [Host] in
theorem TabHeld.keep {n : Nat} {p : BitVec 64} {z : List E} {d d' : DataMem} {Y : List (BitVec 64 × Nat)} (h : TabHeld X p n z d) (hs : OwnSame Y d d') (hY : ∀ b ∈ X, b ∈ Y) : TabHeld (new ++ X) p n z d' :=
  ⟨List.mem_append_right _ h.held, h.len, h.tab.keep (own_eqs hs (hY _ h.held)) (by rw [Array.length_toList, ProverAsm.Mle.eqTable_size, h.len])⟩

/-- **From directive 1277 to 1292**: the lower factor. -/
theorem table_lo (hp : Placed recCode k) (hspec : EqTableSerialSpec rt Se) (hSe : Se + 64 + (recFrame + 8) ≤ S) (h152 : 152 ≤ Se) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (h10 : 10 ≤ r.point.length) (hfi : r.first + 192 = a.nTerms) (h : Ring' σ' lines pb sp threads r x rp X st.data) (hc : Copied a m0 threads r pt X st.data) (r15 : reg st.data .r15 = pt) (hpc : st.pc = Host.addrOf (k + 1277)) (hr : Reaches s0 st)
    (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ2 p, Ring' σ2 lines pb sp threads r x rp ([tabBlock p (lowHalf (a.win r))] ++ X) st'.data → Copied a m0 threads r pt ([tabBlock p (lowHalf (a.win r))] ++ X) st'.data → FrWords m0 1504 (tabWords p (lowHalf (a.win r))) st'.data →
      TabHeld ([tabBlock p (lowHalf (a.win r))] ++ X) p (lowHalf (a.win r)) (a.loPart r) st'.data.dmem → FrWord m0 88 pt.toNat st'.data → reg st'.data .rbx = BitVec.ofNat 64 (lowHalf (a.win r)) → reg st'.data .r15 = pt → st'.pc = Host.addrOf (k + 1292) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf' : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have Z := zero_sizes hE threads
  obtain ⟨z1, z2, -⟩ := Z.mu
  have hwin : a.win r ≤ r.point.length := by unfold RecArgs.win; omega
  have hw10 : 10 ≤ a.win r := by unfold RecArgs.win; rw [Z.terms.1]; omega
  have hw24 : a.win r ≤ 24 := by unfold RecArgs.win; rw [Z.terms.1]; omega
  obtain ⟨p1, p2, p3, -⟩ := parts_len hw10 hw24 hwin
  have hs := size_a (threads := threads) hfi Z.row
  have hk := h.base.kept
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (a.win r), pt]
  have hA : WideAt m0 recFrame [] atR4 g := rfl
  refine seg_walk H hS hp hk wR4 hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hpc (fun q hq ↦ ?_) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨rfl, trivial⟩ hr ⟨fun s1 hl r1 ↦ ?_, trivial⟩
  · simp only [atR4, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr h.r13)
    · exact .inr (.inr r15)
  obtain ⟨M1, w1, g1, g1p⟩ := seg_leaf H hAr hS hk hA ProverAsm.Whir.Rec.OpenFirst.extra_nil (fun _ hb ↦ hb) hl (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8), (0, 96, 104), (0, 3144, 3168)]) rfl (by omega) (by decide +kernel) fun q hq ↦ .inl (by revert q; decide)
  have hv := half_eval (a.win r) (by omega)
  have hpt : ∀ i (hi : i < (a.loPart r).length), EAt s1.data.dmem (off (off (pt, 24 * a.win r).1 0) (24 * i)) (a.loPart r)[i] := fun i hi ↦ by
    have hi' : i < a.win r := by omega
    have h1 := hc.point i (by rw [List.length_take]; omega)
    have e : (a.loPart r)[i] = (r.point.take (a.win r))[i]'(by rw [List.length_take]; omega) := List.getElem_take
    rw [e, show off (pt, 24 * a.win r).1 0 = pt from BitVec.add_zero _]
    exact ((own_eqs M1.same (mem_left hc.held)).sub (o := 24 * i) (k := 24) (by show 24 * i + 24 ≤ 24 * a.win r; omega)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) h1
  refine eqSer_call hspec hSe h152 hE hI htb (Mid.start M1.kept) hl.2.2.1 r1 (o := 1504) (e := 0) (b := (pt, 24 * a.win r)) (z := a.loPart r) (by decide) (mem_left hc.held) (by show 0 + 24 * (a.loPart r).length ≤ 24 * a.win r; omega) (by omega) (by omega) hpt (g1p .rdi rfl) ((g1 .rsi rfl).trans (BitVec.add_zero _).symm)
    (by rw [p3]; exact (g1 .rdx rfl).trans hv) stop fun s2 σ2 p M2' pc2 g2 w2 v2 r2 ↦ ?_
  rw [p3] at M2' w2
  have M2 := M1.trans M2'
  refine cont s2 σ2 p (h.grow M2 (by decide +kernel) ((g2 .r13 rfl).trans ((g1 .r13 rfl).trans h.r13.symm)) ((g2 .r14 rfl).trans (g1 .r14 rfl))) (hc.keep hs M2 (by decide +kernel)) w2 ⟨List.mem_cons_self, p3, tab_of v2⟩ ?_ ((g2 .rbx rfl).trans ((g1 .rbx rfl).trans hv)) ((g2 .r15 rfl).trans (g1 .r15 rfl)) (pc2.trans hl.2.2.2) r2
  exact M2'.frame.frWord (w1 (o := 88) (v := .var 19) (by decide +kernel)) (by decide) (by decide)

/-- **From directive 1292 to 1298**: the upper factor. -/
theorem table_hi (hp : Placed recCode k) (hspec : EqTableSerialSpec rt Se) (hSe : Se + 64 + (recFrame + 8) ≤ S) (h152 : 152 ≤ Se) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (h10 : 10 ≤ r.point.length) (hfi : r.first + 192 = a.nTerms) (h : Ring' σ' lines pb sp threads r x rp X st.data) (hc : Copied a m0 threads r pt X st.data) {lo : BitVec 64} (w1504 : FrWords m0 1504 (tabWords lo (lowHalf (a.win r))) st.data)
    (hlo : TabHeld X lo (lowHalf (a.win r)) (a.loPart r) st.data.dmem) (w88 : FrWord m0 88 pt.toNat st.data) (rbx : reg st.data .rbx = BitVec.ofNat 64 (lowHalf (a.win r))) (r15 : reg st.data .r15 = pt) (hpc : st.pc = Host.addrOf (k + 1292)) (hr : Reaches s0 st)
    (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ2 p, Ring' σ2 lines pb sp threads r x rp ([tabBlock p (a.win r - lowHalf (a.win r))] ++ X) st'.data → Copied a m0 threads r pt ([tabBlock p (a.win r - lowHalf (a.win r))] ++ X) st'.data → FrWords m0 1504 (tabWords lo (lowHalf (a.win r))) st'.data →
      FrWords m0 1680 (tabWords p (a.win r - lowHalf (a.win r))) st'.data → TabHeld ([tabBlock p (a.win r - lowHalf (a.win r))] ++ X) lo (lowHalf (a.win r)) (a.loPart r) st'.data.dmem →
      TabHeld ([tabBlock p (a.win r - lowHalf (a.win r))] ++ X) p (a.win r - lowHalf (a.win r)) (a.hiPart r) st'.data.dmem → FrWord m0 88 pt.toNat st'.data → st'.pc = Host.addrOf (k + 1298) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf' : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have Z := zero_sizes hE threads
  obtain ⟨z1, z2, -⟩ := Z.mu
  have hwin : a.win r ≤ r.point.length := by unfold RecArgs.win; omega
  have hw10 : 10 ≤ a.win r := by unfold RecArgs.win; rw [Z.terms.1]; omega
  have hw24 : a.win r ≤ 24 := by unfold RecArgs.win; rw [Z.terms.1]; omega
  obtain ⟨p1, p2, -, p3⟩ := parts_len hw10 hw24 hwin
  have hs := size_a (threads := threads) hfi Z.row
  have hk := h.base.kept
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (a.win r), pt, BitVec.ofNat 64 (lowHalf (a.win r))]
  have hA : WideAt m0 recFrame [] atR5 g := rfl
  refine seg_walk H hS hp hk wR5 hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hpc (fun q hq ↦ ?_) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨rfl, trivial⟩ hr ⟨fun s1 hl r1 ↦ ?_, trivial⟩
  · simp only [atR5, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr h.r13)
    · exact .inr (.inr r15)
    · exact .inr (.inr rbx)
  obtain ⟨M1, w1, g1, g1p⟩ := seg_leaf H hAr hS hk hA ProverAsm.Whir.Rec.OpenFirst.extra_nil (fun _ hb ↦ hb) hl (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8)]) rfl (by omega) (by decide +kernel) fun q hq ↦ .inl (by revert q; decide)
  have hsi : reg s1.data .rsi = off pt (24 * lowHalf (a.win r)) := by
    have h1 : reg s1.data .rsi = BinOp.apply .add .W64 pt (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 (lowHalf (a.win r))) (BinOp.apply .mul .W64 (BitVec.ofNat 64 (lowHalf (a.win r))) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) := g1 .rsi rfl
    rw [h1, mul_nat64, add_nat64, mul_nat64, show (lowHalf (a.win r) + lowHalf (a.win r) * 2) * 8 = 24 * lowHalf (a.win r) by omega]
    simp only [BinOp.apply, low_W64, ext_W64, off]
  have hpt : ∀ i (hi : i < (a.hiPart r).length), EAt s1.data.dmem (off (off (pt, 24 * a.win r).1 (24 * lowHalf (a.win r))) (24 * i)) (a.hiPart r)[i] := fun i hi ↦ by
    have hi' : lowHalf (a.win r) + i < a.win r := by omega
    have h1 := hc.point (lowHalf (a.win r) + i) (by rw [List.length_take]; omega)
    have e : (a.hiPart r)[i] = (r.point.take (a.win r))[lowHalf (a.win r) + i]'(by rw [List.length_take]; omega) := List.getElem_drop
    rw [e, off_off, show 24 * lowHalf (a.win r) + 24 * i = 24 * (lowHalf (a.win r) + i) by omega]
    exact ((own_eqs M1.same (mem_left hc.held)).sub (o := 24 * (lowHalf (a.win r) + i)) (k := 24) (by show 24 * (lowHalf (a.win r) + i) + 24 ≤ 24 * a.win r; omega)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) h1
  refine eqSer_call hspec hSe h152 hE hI htb M1 hl.2.2.1 r1 (o := 1680) (e := 24 * lowHalf (a.win r)) (b := (pt, 24 * a.win r)) (z := a.hiPart r) (by decide) (mem_left hc.held) (by show 24 * lowHalf (a.win r) + 24 * (a.hiPart r).length ≤ 24 * a.win r; omega) (by omega) (by omega) hpt (g1p .rdi rfl) hsi
    (by rw [p3]; exact (g1 .rdx rfl).trans (sub_nat64 (by omega))) stop fun s2 σ2 p M2 pc2 g2 w2 v2 r2 ↦ ?_
  rw [p3] at M2 w2
  exact cont s2 σ2 p (h.grow M2 (by decide +kernel) ((g2 .r13 rfl).trans ((g1 .r13 rfl).trans h.r13.symm)) ((g2 .r14 rfl).trans (g1 .r14 rfl))) (hc.keep hs M2 (by decide +kernel)) (words_stay w1504 M2.frame (show clear _ 1504 24 = true by decide) (show 1504 + 24 ≤ frN by decide)) w2 (hlo.keep M2.same fun _ hb ↦ mem_left hb)
    ⟨List.mem_cons_self, p3, tab_of v2⟩ (M2.frame.frWord w88 (by decide) (by decide)) (pc2.trans hl.2.2.2) r2

/-- **From directive 1298 to 1310**: the tables of the first 128 weights; the two factors' words go to registers and to other words. -/
theorem fold_a (hp : Placed recCode k) (hpb : Placed ProverX64V3Clmul.Field.BitFoldNew.code kb) (hmal : MallocSpec rt Sr) (hset : MemsetSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hSr : newStack Sr + (recFrame + 8) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hfi : r.first + 192 = a.nTerms) (h : Ring' σ' lines pb sp threads r x rp X st.data) (hc : Copied a m0 threads r pt X st.data) {lo hi : BitVec 64} {nl nh : Nat}
    (hnl : nl ≤ 24) (hnh : nh ≤ 24) (w1504 : FrWords m0 1504 (tabWords lo nl) st.data) (w1680 : FrWords m0 1680 (tabWords hi nh) st.data) (hlo : TabHeld X lo nl (a.loPart r) st.data.dmem) (hhi : TabHeld X hi nh (a.hiPart r) st.data.dmem)
    (w88 : FrWord m0 88 pt.toNat st.data) (hpc : st.pc = Host.addrOf (k + 1298)) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ2 t N, Ring' σ2 lines pb sp threads r x rp (foldPair t N 16 ++ X) st'.data → Copied a m0 threads r pt (foldPair t N 16 ++ X) st'.data → TabHeld (foldPair t N 16 ++ X) lo nl (a.loPart r) st'.data.dmem → TabHeld (foldPair t N 16 ++ X) hi nh (a.hiPart r) st'.data.dmem →
      BitFoldAt st'.data.dmem (fr m0 1504) (a.foldA threads r) → foldBlocks st'.data.dmem (fr m0 1504) = [(t, 24 * 259 * 16), (N, 64 * (24 * 16))] → FrWord m0 88 pt.toNat st'.data → FrWord m0 464 (2 ^ nh) st'.data → FrWord m0 96 hi.toNat st'.data →
      reg st'.data .rbx = BitVec.ofNat 64 (2 ^ nl) → reg st'.data .r15 = lo → reg st'.data .rbp = BitVec.ofNat 64 (2 ^ nl) → reg st'.data .r12 = BitVec.ofNat 64 (2 ^ nh) → st'.pc = Host.addrOf (k + 1310) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf' : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have Z := zero_sizes hE threads
  have hs := size_a (threads := threads) hfi Z.row
  have hk := h.base.kept
  have hl2 : 2 ^ nl < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hh2 : 2 ^ nh < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (2 ^ nl), lo, BitVec.ofNat 64 (2 ^ nl), BitVec.ofNat 64 (2 ^ nh), hi, BitVec.ofNat 64 (2 ^ nh)]
  have hA : WideAt m0 recFrame [] atR6 g := rfl
  have nw : ∀ {o n : Nat}, n < 2 ^ 64 → FrWord m0 o n st.data → FrWord m0 o (BitVec.ofNat 64 n).toNat st.data := fun hn hw ↦ by rwa [nat64 hn]
  refine seg_walk H hS hp hk wR6 hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hpc (fun q hq ↦ .inl (List.mem_singleton.mp hq)) (fun w' hw' ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨rfl, trivial⟩ hr ⟨fun s1 hl r1 ↦ ?_, trivial⟩
  · simp only [atR6, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, nw hl2 (w1504 0 (show 0 < 3 by decide))⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, w1504 1 (show 1 < 3 by decide)⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, nw hl2 (w1504 2 (show 2 < 3 by decide))⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, nw hh2 (w1680 0 (show 0 < 3 by decide))⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, w1680 1 (show 1 < 3 by decide)⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, nw hh2 (w1680 2 (show 2 < 3 by decide))⟩⟩
  obtain ⟨M1, w1, g1, g1p⟩ := seg_leaf H hAr hS hk hA ProverAsm.Whir.Rec.OpenFirst.extra_nil (fun _ hb ↦ hb) hl (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8), (0, 104, 112), (0, 472, 480)]) rfl (by omega) (by decide +kernel) fun q hq ↦ .inl (by revert q; decide)
  have hcA : EsAt s1.data.dmem (fr m0 3160) (a.foldA threads r).toList := by
    refine Eqs.es (M1.frame.fr ?_ ?_) hc.rowA <;> rw [Array.length_toList, hs.1] <;> decide
  refine foldNew_call hpb hmal hset hcpy H hAr hSr (Mid.start M1.kept) hl.2.2.1 r1 (o := 1504) (q := 3160) (ws := a.foldA threads r) (nc := 16) (by decide) (by rw [hs.1]; decide) ⟨hs.1, by decide⟩ hcA (g1p .rdi rfl) (g1p .rsi rfl)
    (by rw [hs.1]; exact g1 .rdx rfl) stop fun s2 σ2 t N M2' pc2 g2 b2 e2 r2 ↦ ?_
  have M2 := M1.trans M2'
  have mw : ∀ {o x : Nat}, FrWord m0 o x s1.data → clear ([] ++ [(1504, 1504 + 56)]) o = true → o + 8 ≤ frN → FrWord m0 o x s2.data := fun hw hc ho ↦ M2'.frame.frWord hw hc ho
  refine cont s2 σ2 t N (h.grow (new := foldPair t N 16) M2 (by decide +kernel) ((g2 .r13 rfl).trans (g1 .r13 rfl)) ((g2 .r14 rfl).trans (g1 .r14 rfl))) (hc.keep hs M2 (by decide +kernel)) (hlo.keep M2.same fun _ hb ↦ mem_left hb) (hhi.keep M2.same fun _ hb ↦ mem_left hb) b2 e2
    (M2.frame.frWord w88 (by decide) (by decide)) ?_ (mw (w1 (o := 96) (v := .var 22) (by decide +kernel)) (by decide) (by decide)) ((g2 .rbx rfl).trans (g1 .rbx rfl)) ((g2 .r15 rfl).trans (g1 .r15 rfl)) ((g2 .rbp rfl).trans (g1 .rbp rfl)) ((g2 .r12 rfl).trans (g1 .r12 rfl)) (pc2.trans hl.2.2.2) r2
  have h1 : FrWord m0 464 (BitVec.ofNat 64 (2 ^ nh)).toNat s1.data := w1 (o := 464) (v := .var 21) (by decide +kernel)
  rw [nat64 hh2] at h1
  exact mw h1 (by decide) (by decide)

/-- **From directive 1310 to 1314**: the tables of the last 64 weights. -/
theorem fold_b (hp : Placed recCode k) (hpb : Placed ProverX64V3Clmul.Field.BitFoldNew.code kb) (hmal : MallocSpec rt Sr) (hset : MemsetSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hSr : newStack Sr + (recFrame + 8) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hfi : r.first + 192 = a.nTerms) (h : Ring' σ' lines pb sp threads r x rp X st.data) (hc : Copied a m0 threads r pt X st.data)
    (hpc : st.pc = Host.addrOf (k + 1310)) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ2 t N, Ring' σ2 lines pb sp threads r x rp (foldPair t N 8 ++ X) st'.data → Mid rt S σ T pool wp tb cell sc taken a.ps m0 st.data.dmem (X ++ laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks)) recFrame σ2 lines
        (foldPair t N 8 ++ (X ++ laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks))) [(0, 0), (1680, 1680 + 56)] st'.data →
      BitFoldAt st'.data.dmem (fr m0 1680) (a.foldB threads r) → foldBlocks st'.data.dmem (fr m0 1680) = [(t, 24 * 259 * 8), (N, 64 * (24 * 8))] →
      (∀ q, calleeSaved q = true → reg st'.data q = reg st.data q) → st'.pc = Host.addrOf (k + 1314) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf' : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have Z := zero_sizes hE threads
  have hs := size_a (threads := threads) hfi Z.row
  have hk := h.base.kept
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []
  have hA : WideAt m0 recFrame [] atR7 g := rfl
  refine seg_walk H hS hp hk wR7 hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hpc (fun q hq ↦ .inl (List.mem_singleton.mp hq)) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨rfl, trivial⟩ hr ⟨fun s1 hl r1 ↦ ?_, trivial⟩
  obtain ⟨M1, -, g1, g1p⟩ := seg_leaf H hAr hS hk hA ProverAsm.Whir.Rec.OpenFirst.extra_nil (fun _ hb ↦ hb) hl (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8)]) rfl (by omega) (by decide +kernel) fun q hq ↦ .inl (by revert q; decide)
  have hcB : EsAt s1.data.dmem (fr m0 6232) (a.foldB threads r).toList := by
    refine Eqs.es (M1.frame.fr ?_ ?_) hc.rowB <;> rw [Array.length_toList, hs.2] <;> decide
  refine foldNew_call hpb hmal hset hcpy H hAr hSr M1 hl.2.2.1 r1 (o := 1680) (q := 6232) (ws := a.foldB threads r) (nc := 8) (by decide) (by rw [hs.2]) ⟨hs.2, by decide⟩ hcB (g1p .rdi rfl) (g1p .rsi rfl)
    (by rw [hs.2]; exact g1 .rdx rfl) stop fun s2 σ2 t N M2 pc2 g2 b2 e2 r2 ↦ ?_
  have gg : ∀ q, calleeSaved q = true → reg s2.data q = reg st.data q := fun q hq ↦ (g2 q hq).trans (by cases q <;> first | exact absurd hq (by decide) | exact g1 .rbx rfl | exact g1 .rbp rfl | exact g1 .r12 rfl | exact g1 .r13 rfl | exact g1 .r14 rfl | exact g1 .r15 rfl)
  exact cont s2 σ2 t N (h.grow (new := foldPair t N 8) M2 (by decide +kernel) (gg .r13 rfl) (gg .r14 rfl)) M2 b2 e2 gg (pc2.trans hl.2.2.2) r2

end

#guard_axioms table_lo
#guard_axioms table_hi
#guard_axioms fold_a
#guard_axioms fold_b

end

end ProverAsm.Whir.Rec.Zero
