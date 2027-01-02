module

public import ProverAsm.Whir.Rec.Zero.RingPoint
import all ProverAsm.Whir.Rec.Zero.RingWalks
import ProverAsm.Whir.Rec.Zero.LayArith
import ProverAsm.Bus.X64.LayoutTables.Heap
import ProverAsm.Whir.Rec.Commit.Copy
import ProverAsm.Whir.Rec.Kit.Memcpy
import ProverAsm.Whir.Rec.Weights.FoldKit
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Whir.Rec.OpenFirst.Mid8
import ProverAsm.Whir.Rec.Kit.WideWalk
import ProverAsm.Heavy

/-!
# The ring's point and weights are copied (x86-64)

`point_copy`: from directive 1257 to 1265: the point's coordinates inside a lane are in the new block. `weights_copy`: from 1265 to 1277: the ring's 192 weights, from the last row of `A`, in the frame at words 3160 and 6232.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Model.Whir.StackOpen (Ring)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ring's first 128 weights and its last 64, in the last row of `A`. -/
def _root_.ProverAsm.Contract.Whir.RecArgs.foldA (a : RecArgs) (threads : Nat) (r : Ring) : Array E := (lastRow a threads).extract r.first (r.first + 128)
def _root_.ProverAsm.Contract.Whir.RecArgs.foldB (a : RecArgs) (threads : Nat) (r : Ring) : Array E := (lastRow a threads).extract (r.first + 128) (r.first + 192)

/-- The coordinates of the ring's point inside a lane, at `p`. -/
def PointAt (a : RecArgs) (r : Ring) (d : DataMem) (p : BitVec 64) : Prop := ∀ i (h : i < (r.point.take (a.win r)).length), EAt d (off p (24 * i)) (r.point.take (a.win r))[i]

end

public section

/-- **A slice of a vector's elements, copied.** -/
theorem es_slice {d d' : DataMem} {p q : BitVec 64} {xs A B C : List E} (e : xs = A ++ (B ++ C)) (h : EsAt d p xs) (hm : Moves d d' (off p (24 * A.length)) q (24 * B.length)) (hw : NoWrap q (24 * B.length)) : EsAt d' q B := by
  have hl : ∀ x : E, x.toBytes.length = 24 := NativeProver.Transcript.length_toBytes
  have lA : (A.flatMap E.toBytes).length = 24 * A.length := length_flatMap hl A
  have lB : (B.flatMap E.toBytes).length = 24 * B.length := length_flatMap hl B
  refine ⟨hw, fun i hi ↦ ?_⟩
  have e2 : xs.flatMap E.toBytes = A.flatMap E.toBytes ++ (B.flatMap E.toBytes ++ C.flatMap E.toBytes) := by rw [e, List.flatMap_append, List.flatMap_append]
  have hi2 : 24 * A.length + i < (xs.flatMap E.toBytes).length := by
    rw [e2, List.length_append, List.length_append]
    omega
  have h2 := h.2 (24 * A.length + i) hi2
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h2
  rw [hm i (by omega)]
  refine h2.trans (congrArg some ?_)
  simp only [e2]
  rw [List.getElem_append_right (by omega)]
  simp only [lA, Nat.add_sub_cancel_left]
  rw [List.getElem_append_left hi]

theorem extract_split (row : Array E) {i j k : Nat} (h1 : i ≤ j) (h2 : j ≤ k) (h3 : k ≤ row.size) :
    (row.toList = row.toList.take i ++ ((row.extract i j).toList ++ row.toList.drop j) ∧ (row.toList.take i).length = i ∧ (row.extract i j).toList.length = j - i) := by
  refine ⟨?_, by rw [List.length_take, Array.length_toList]; omega, by rw [Array.length_toList, Array.size_extract]; omega⟩
  rw [Array.toList_extract, List.extract_eq_take_drop]
  have e : row.toList.drop j = (row.toList.drop i).drop (j - i) := by rw [List.drop_drop, Nat.add_sub_cancel' h1]
  rw [e, List.take_append_drop, List.take_append_drop]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ2 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m m' mA : MachineData} {lines l2 : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {k threads : Nat} {st s0 s2 : MachineState} {R : MachineState → Prop} {X X' own2 own' : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} {r : Ring} {x rp pt : BitVec 64}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Ring'" => RingBase rt S σ T pool wp tb cell sc a m0

/-- **From directive 1257 to 1265**: the point's copy. -/
theorem point_copy (hp : Placed recCode k) (hcpy : MemcpySpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hrs : a.B.terms.rings = [r]) (h10 : 10 ≤ r.point.length) (h : Ring' σ' lines pb sp threads r x rp [(pt, 24 * a.win r), (x, 176)] st.data) (pt0 : pt ≠ 0) (erp : rp = pw st.data.dmem (fr m0 1264))
    (rax : reg st.data .rax = pt) (rbx : reg st.data .rbx = BitVec.ofNat 64 r.first) (rbp : reg st.data .rbp = pw st.data.dmem (off rp 80)) (r15 : reg st.data .r15 = BitVec.ofNat 64 (24 * a.win r)) (hpc : st.pc = Host.addrOf (k + 1257)) (hr : Reaches s0 st)
    (cont : ∀ st', Ring' σ' lines pb sp threads r x rp [(pt, 24 * a.win r), (x, 176)] st'.data → PointAt a r st'.data.dmem pt → reg st'.data .r15 = pt → reg st'.data .r12 = (Kraken.label! "memcpy").toBitVec → reg st'.data .rbx = BitVec.ofNat 64 r.first → st'.pc = Host.addrOf (k + 1265) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf' : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have Z := zero_sizes hE threads
  obtain ⟨z1, z2, -⟩ := Z.mu
  have hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines ((pt, 24 * a.win r) :: (x, 176) :: (laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks))) st.data := by rw [app_two]; exact h.base.kept
  have hwin : a.win r ≤ r.point.length := by unfold RecArgs.win; omega
  have hw10 : 10 ≤ a.win r := by unfold RecArgs.win; rw [Z.terms.1]; omega
  have hw24 : a.win r ≤ 24 := by unfold RecArgs.win; rw [Z.terms.1]; omega
  have hsO : ∀ b ∈ stayBlocks a m0.dmem, b ∈ (x, 176) :: (laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks)) := fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hb))
  have hsO2 : ∀ b ∈ stayBlocks a m0.dmem, b ∈ (pt, 24 * a.win r) :: (x, 176) :: (laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks)) := fun b hb ↦ List.mem_cons_of_mem _ (hsO b hb)
  obtain ⟨hRg, -⟩ := ring_at (terms_now hE h.base h.lanes.terms) hrs
  rw [← erp] at hRg
  have hPt : ∀ i (h : i < r.point.length), EAt st.data.dmem (off (pw st.data.dmem (off rp 80)) (24 * i)) r.point[i] := by
    have h1 := hRg.1
    exact h1.1.2.2.2.2.2.2
  obtain ⟨c, hcs, ec, hcn⟩ : ∃ c ∈ stayBlocks a m0.dmem, c.1 = pw st.data.dmem (off rp 80) ∧ 24 * r.point.length ≤ c.2 := by
    rcases hRg.1.2 with h | ⟨b, hb, h1, h2⟩
    · omega
    · exact ⟨b, hb, h1, h2⟩
  -- The point.
  obtain ⟨hEg, hgw⟩ := got_region H hk (l := "memcpy") (by decide)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gotAddr "memcpy", pt, c.1, BitVec.ofNat 64 (24 * a.win r)]
  have hA : WideAt m0 recFrame [(gotAddr "memcpy", 8)] atR2 g := rfl
  refine seg_walk H hS hp hk wR2 hA hEg hpc (fun q hq ↦ ?_) (fun w' hw' ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, rfl, trivial⟩ hr ⟨fun s1 hl _ ↦ ?_, fun s1 hl r1 ↦ ?_, trivial⟩
  · simp only [atR2, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rax)
    · exact .inr (.inr (rbp.trans ec.symm))
    · exact .inr (.inr r15)
  · obtain rfl := List.mem_singleton.mp hw'
    exact ⟨rfl, .inr ⟨0, _, rfl, rfl, hgw⟩⟩
  · obtain rfl := List.mem_singleton.mp hq
    exact ⟨0, _, rfl, rfl, rfl⟩
  · have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 pt pt) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [and_self64] at h1
    exact absurd ((is_eq h1).mpr rfl) pt0
  obtain ⟨M1, -, g1, -⟩ := seg_leaf H hAr hS hk hA hEg (fun _ hb ↦ hb) hl (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8)]) rfl (by omega) (by decide +kernel) fun q hq ↦ .inl (by revert q; decide)
  have hsame1 := M1.same
  have hdx : (reg s1.data .rdx).toNat = 24 * a.win r := by rw [g1 .rdx rfl]; exact nat64 (by omega)
  refine memcpy_step (F := recFrame) hcpy H hAr (own := (x, 176) :: (laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks))) (p := pt) (c := 24 * a.win r) (q := c.1) (c' := c.2) M1.kept (by decide) (by decide) hSr hl.2.2.1 r1 (g1 .rdi rfl) (g1 .rsi rfl) hdx (hsO c hcs) (by omega)
    fun s2 p2 k2 b2 f2 o2 g2 r2 ↦ ?_
  have M2 := (M1.less fun b hb ↦ List.mem_cons_of_mem (pt, 24 * a.win r) hb).trans_keep (own1 := (x, 176) :: (laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks))) ⟨⟨k2, f2, fun b hb ↦ o2 b (List.mem_cons_of_mem _ hb), fun b hb ↦ List.mem_cons_of_mem _ hb⟩, fun q hq ↦ o2 _ List.mem_cons_self q hq⟩
  have hB2 : Ring' σ' lines pb sp threads r x rp [(pt, 24 * a.win r), (x, 176)] s2.data := h.keep M2 (app_two _ _ _ _) (fun b hb ↦ List.mem_cons_of_mem _ hb) (by decide +kernel) ((g2 .r13 rfl).trans (g1 .r13 rfl)) ((g2 .r14 rfl).trans (g1 .r14 rfl))
  have hmap1 : Mapped s1.data.dmem c.1 (24 * a.win r) := by
    have := (part H M1.kept (hsO2 c hcs) (o := 0) (n := 24 * a.win r) (by omega)).1
    rwa [show off c.1 0 = c.1 from BitVec.add_zero _] at this
  have hP2 : PointAt a r s2.data.dmem pt := fun i hi ↦ by
    rw [List.length_take] at hi
    rw [List.getElem_take]
    have h1 := hPt i (by omega)
    rw [← ec] at h1
    have e1 : Eqs st.data.dmem s1.data.dmem (off c.1 (24 * i)) 24 := (Eqs.ofOwn hsame1 (p := c.1) (n := c.2) (.inr ⟨c, hsO2 c hcs, rfl, Nat.le_refl _⟩)).sub (by omega)
    have h2 : BytesAt s1.data.dmem _ r.point[i].toBytes := e1.bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) h1
    have mv : Moves s1.data.dmem s2.data.dmem (off c.1 (24 * i)) (off pt (24 * i)) 24 := ProverAsm.Bus.X64.LayoutTables.same_of_bytesOf b2 hmap1 (by omega)
    exact fun j hj ↦ (mv j (by rw [NativeProver.Transcript.length_toBytes] at hj; exact hj)).trans (h2 j hj)
  exact cont s2 hB2 hP2 ((g2 .r15 rfl).trans (g1 .r15 rfl)) ((g2 .r12 rfl).trans (g1 .r12 rfl)) ((g2 .rbx rfl).trans ((g1 .rbx rfl).trans rbx)) (p2.trans hl.2.2.2) r2

/-- **From directive 1265 to 1277**: the weights' copy. -/
theorem weights_copy (hp : Placed recCode k) (hcpy : MemcpySpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hfi : r.first + 192 = a.nTerms) (hB2 : Ring' σ' lines pb sp threads r x rp [(pt, 24 * a.win r), (x, 176)] s2.data) (hP2 : PointAt a r s2.data.dmem pt) (r15 : reg s2.data .r15 = pt) (r12 : reg s2.data .r12 = (Kraken.label! "memcpy").toBitVec) (rbx : reg s2.data .rbx = BitVec.ofNat 64 r.first) (hpc2 : s2.pc = Host.addrOf (k + 1265))
    (r2 : Reaches s0 s2)
    (cont : ∀ st', Ring' σ' lines pb sp threads r x rp [(pt, 24 * a.win r), (x, 176)] st'.data → PointAt a r st'.data.dmem pt → EsAt st'.data.dmem (fr m0 3160) (a.foldA threads r).toList → EsAt st'.data.dmem (fr m0 6232) (a.foldB threads r).toList →
      reg st'.data .r15 = pt → st'.pc = Host.addrOf (k + 1277) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R s2 := by
  have hrf' : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have Z := zero_sizes hE threads
  have hk2 : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines ((pt, 24 * a.win r) :: (x, 176) :: (laneBlocks m0 1168 s2.data ++ (stayBlocks a m0.dmem ++ pb.blocks))) s2.data := by rw [app_two]; exact hB2.base.kept
  obtain ⟨pa, hv, he⟩ := hB2.lanes.rowsA
  obtain ⟨cp, u0, u8, u16, ucap, -⟩ := id hv
  have hsz : (lastRow a threads).size = a.nTerms := Z.row
  rw [Array.length_toList] at ucap
  have ucap' : a.nTerms ≤ cp := by rw [← hsz]; exact ucap
  have hbA : (pa, 24 * cp) ∈ (pt, 24 * a.win r) :: (x, 176) :: (laneBlocks m0 1168 s2.data ++ (stayBlocks a m0.dmem ++ pb.blocks)) := by
    have h1 : (pa, 24 * cp) ∈ blkAt s2.data.dmem (fr m0 (1168 + 160)) 24 := by
      unfold blkAt
      rw [usize_word u0, ite_eq_right (by omega), usize_word u8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact List.mem_singleton_self _
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h1)))))
  have w280 : FrWord m0 280 pa.toNat s2.data := by
    have h1 := hB2.row
    have e : wordOf s2.data.dmem (fr m0 1336) 8 = pa.toNat := by
      have := usize_word u8
      rwa [← fr_off] at this
    rwa [e] at h1
  let g3 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 r.first, pa]
  have hA3 : WideAt m0 recFrame [] atR3 g3 := rfl
  refine seg_walk H hS hp hk2 wR3 hA3 ProverAsm.Whir.Rec.OpenFirst.extra_nil hpc2 (fun q hq ↦ ?_) (fun w' hw' ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨rfl, trivial⟩ r2 ⟨fun s3 hl3 r3 ↦ ?_, trivial⟩
  · simp only [atR3, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr r12)
    · exact .inr (.inr rbx)
  · obtain rfl := List.mem_singleton.mp hw'
    exact ⟨rfl, .inl ⟨rfl, by decide, w280⟩⟩
  obtain ⟨M3, -, g3', g3p⟩ := seg_leaf H hAr hS hk2 hA3 ProverAsm.Whir.Rec.OpenFirst.extra_nil (fun _ hb ↦ hb) hl3 (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8)]) rfl (by omega) (by decide +kernel) fun q hq ↦ .inl (by revert q; decide)
  have hsi : reg s3.data .rsi = off pa (24 * r.first) := by
    have h1 : reg s3.data .rsi = BinOp.apply .add .W64 pa (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 r.first) (BinOp.apply .mul .W64 (BitVec.ofNat 64 r.first) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) := g3' .rsi rfl
    rw [h1, mul_nat64, add_nat64, mul_nat64, show (r.first + r.first * 2) * 8 = 24 * r.first by omega]
    simp only [BinOp.apply, low_W64, ext_W64, off]
  have hle : 24 * r.first + 4608 ≤ (pa, 24 * cp).2 := by show 24 * r.first + 4608 ≤ 24 * cp; omega
  obtain ⟨q1, q2, q3, q4⟩ := part H M3.kept hbA hle
  obtain ⟨t1, -, -, t4⟩ := slot_region H hAr M3.kept (by decide) hSr (o := 3160) (k := 4608) (by decide)
  have hdi3 : reg s3.data .rdi = fr m0 3160 := g3p .rdi rfl
  refine copy_step H hAr hcpy hSr M3 hl3.2.2.1 r3 (o := 3160) (n := 4608) (p := off pa (24 * r.first)) (by decide) hdi3 hsi (by rw [g3' .rdx rfl]; exact nat64 (by decide)) q1 q2
    (Fragment.apart_of_disjoint (by decide) (by decide) t1 q2 fun q h1 h2 ↦ q4 q h2 (t4 q h1).2.2.2.2.2) fun s4 M4 p4 g4 b4 r4 ↦ ?_
  have hB4 : Ring' σ' lines pb sp threads r x rp [(pt, 24 * a.win r), (x, 176)] s4.data := hB2.keep M4 (app_two _ _ _ _) (fun b hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) (by decide +kernel) ((g4 .r13 rfl).trans (g3' .r13 rfl)) ((g4 .r14 rfl).trans (g3' .r14 rfl))
  have he3 : EsAt s3.data.dmem pa (lastRow a threads).toList := by
    refine (Eqs.ofOwn M3.same (.inr ⟨_, hbA, rfl, ?_⟩)).es he
    show 24 * (lastRow a threads).toList.length ≤ 24 * cp
    rw [Array.length_toList]
    omega
  have mvW : Moves s3.data.dmem s4.data.dmem (off pa (24 * r.first)) (fr m0 3160) 4608 := b4
  obtain ⟨x1, x2, x3⟩ := extract_split (lastRow a threads) (i := r.first) (j := r.first + 128) (k := r.first + 128) (by omega) (by omega) (by omega)
  obtain ⟨y1, y2, y3⟩ := extract_split (lastRow a threads) (i := r.first + 128) (j := r.first + 192) (k := r.first + 192) (by omega) (by omega) (by omega)
  have t2 := (slot_region H hAr M3.kept (by decide) hSr (o := 6232) (k := 1536) (by decide)).1
  have t3 := (slot_region H hAr M3.kept (by decide) hSr (o := 3160) (k := 3072) (by decide)).1
  refine cont s4 hB4 (fun i hi ↦ ?_) (es_slice x1 he3 ?_ ?_) (es_slice y1 he3 ?_ ?_) ((g4 .r15 rfl).trans ((g3' .r15 rfl).trans r15)) (p4.trans hl3.2.2.2) r4
  · have hi' := hi
    rw [List.length_take] at hi'
    exact ((Eqs.ofOwn M4.same (p := pt) (n := 24 * a.win r) (.inr ⟨(pt, 24 * a.win r), List.mem_cons_self, rfl, Nat.le_refl _⟩)).sub (o := 24 * i) (k := 24) (by omega)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) (hP2 i hi)
  · show Moves _ _ _ _ (24 * ((lastRow a threads).extract r.first (r.first + 128)).toList.length)
    rw [x2, x3]
    exact mvW.mono (by omega)
  · show NoWrap _ (24 * ((lastRow a threads).extract r.first (r.first + 128)).toList.length)
    rw [x3, show 24 * (r.first + 128 - r.first) = 3072 by omega]
    exact t3
  · show Moves _ _ _ _ (24 * ((lastRow a threads).extract (r.first + 128) (r.first + 192)).toList.length)
    rw [y2, y3, show 24 * (r.first + 192 - (r.first + 128)) = 1536 by omega]
    have h1 := mvW.sub (o := 3072) (k := 1536) (by decide)
    rw [off_off, ← fr_off, show 24 * r.first + 3072 = 24 * (r.first + 128) by omega] at h1
    exact h1
  · show NoWrap _ (24 * ((lastRow a threads).extract (r.first + 128) (r.first + 192)).toList.length)
    rw [y3, show 24 * (r.first + 192 - (r.first + 128)) = 1536 by omega]
    exact t2

end

#guard_axioms point_copy
#guard_axioms weights_copy

end

end ProverAsm.Whir.Rec.Zero
