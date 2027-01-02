module

public import ProverAsm.Whir.Rec.Zero.LiftedLanes
public import ProverAsm.Whir.Rec.Zero.RingWalks
import all ProverAsm.Whir.Rec.Zero.RingWalks
import ProverAsm.Whir.Rec.Zero.LayArith
public import ProverAsm.Whir.Rec.Weights.FoldCalls
import ProverAsm.Whir.Rec.Weights.FoldKit
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Whir.Rec.OpenFirst.Mid8
import ProverAsm.Whir.Rec.Kit.WideWalk
import ProverAsm.Heavy

/-!
# The lift starts: the lanes move, the rings' tables get a buffer (x86-64)

`lanes_move`: from directive 1128 (`AtLift`) to 1182: the `LaneRounds` is copied to word 1168, and the buffer for the entries is allocated. The checks of the basis's sizes hold.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the copy writes. -/
def limR0 : List (Nat × Nat × Nat) := [(0, 232, 240), (0, 288, 296), (0, 344, 352), (0, 568, 576), (0, 1176, 1424), (0, 3144, 3152)]

end

public section

theorem app_lanes {α : Type} (A B : List α) : [] ++ A ++ B = A ++ B := rfl

/-- Two words of the frame that hold the same. -/
theorem word_copy {m0 m : MachineData} {o o' x : Nat} (h : FrWord m0 o x m) (h' : FrWord m0 o' x m) : FrWord m0 o (wordOf m.dmem (fr m0 o') 8) m := by
  rw [h'.2]
  exact h

/-- **Bytes move by words.** -/
theorem moves_words {m m' : MachineData} {p p' : BitVec 64} {n : Nat} (h : ∀ j < n, ∃ v, WordAt m.dmem (off p (8 * j)) 8 v ∧ WordAt m'.dmem (off p' (8 * j)) 8 v) : Moves m.dmem m'.dmem p p' (8 * n) := fun i hi ↦ by
  obtain ⟨v, h1, h2⟩ := h (i / 8) (by omega)
  have h3 := h1.byte (i := i % 8) (by omega)
  have h4 := h2.byte (i := i % 8) (by omega)
  have e : 8 * (i / 8) + i % 8 = i := Nat.div_add_mod i 8
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, e] at h3 h4
  rw [h3, h4]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {k threads : Nat} {st s0 : MachineState} {R : MachineState → Prop}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- The refused allocation of the entries' buffer. -/
theorem entries_refused {own : List (BitVec 64 × Nat)} (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k) (hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines own st.data)
    (r15 : reg st.data .r15 = BitVec.ofNat 64 8) (hpc : st.pc = Host.addrOf (k + 1166)) (hr : Reaches s0 st) (stop : ∀ st', Reaches s0 st' → RefusedExit st' → R st') : Eventually (step1 Host.exe) R st :=
  refused8 H hS hp hk wRE1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl r15 rfl rfl hpc hr stop

/-- **The return of the refused allocation** (directive 1182) goes to the one call that ends the run. -/
theorem refused_return {own : List (BitVec 64 × Nat)} (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hAr : Args σ T pool wp tb cell sc taken a.ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines own st.data) (rax : reg st.data .rax = 0) (r15 : reg st.data .r15 = BitVec.ofNat 64 8) (w224 : FrWord m0 224 1 st.data) (hpc : st.pc = Host.addrOf (k + 1182)) (hr : Reaches s0 st)
    (stop : ∀ st', Reaches s0 st' → RefusedExit st' → R st') : Eventually (step1 Host.exe) R st := by
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []
  have hA : WideAt m0 recFrame [] atRE0 g := rfl
  refine seg_walk H hS hp hk wRE0 hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hpc (fun q hq ↦ ?_) (fun w' hw' ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, trivial⟩ hr ⟨fun s1 hl r1 ↦ ?_, trivial⟩
  · simp only [atRE0, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rax)
  · obtain rfl := List.mem_singleton.mp hw'
    exact ⟨rfl, .inl ⟨rfl, by decide, w224⟩⟩
  obtain ⟨M1, -, g1, -⟩ := seg_leaf H hAr hS hk hA ProverAsm.Whir.Rec.OpenFirst.extra_nil (fun _ hb ↦ hb) hl (f' := recFrame) (o := 8) (lim := []) rfl (by omega) (by decide +kernel) fun q hq ↦ absurd hq List.not_mem_nil
  exact entries_refused H hS hp M1.kept ((g1 .r15 rfl).trans r15) hl.2.2 r1 stop

/-- **From directive 1128 to the allocation's return** (1182): RAX is the buffer, or 0. -/
theorem lanes_move (hp : Placed recCode k) (halloc : RustAllocSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hsh : TermsShape a.μ a.B.terms)
    (h : AtLift rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads st.data) (hpc : st.pc = Host.addrOf (k + 1128)) (hr : Reaches s0 st)
    (refused : ∀ st' σ2, CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ2 lines (laneBlocks m0 2176 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks)) st'.data → st'.pc = Host.addrOf (k + 1182) → reg st'.data .rax = 0 → reg st'.data .r15 = BitVec.ofNat 64 8 → FrWord m0 224 1 st'.data →
      Reaches s0 st' → (∀ st'', Reaches st' st'' → RefusedExit st'' → StageStop (recStage k) s0 st'') → Eventually (step1 Host.exe) R st')
    (cont : ∀ st' σ2 x, Mid rt S σ T pool wp tb cell sc taken a.ps m0 st.data.dmem (laneBlocks m0 2176 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks)) recFrame σ2 lines ((x, 176) :: (laneBlocks m0 2176 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks))) (frOf ((0, 0, 8) :: limR0)) st'.data →
      Moves st.data.dmem st'.data.dmem (fr m0 2176) (fr m0 1168) 248 → (FrWord m0 224 1 st'.data ∧ FrWord m0 336 1024 st'.data ∧ FrWord m0 280 (wordOf st'.data.dmem (fr m0 1336) 8) st'.data ∧ FrWord m0 560 a.nTerms st'.data) →
      reg st'.data .rax = x → x ≠ 0 → x.toNat % 8 = 0 → reg st'.data .rbp = BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 2280) 8) → reg st'.data .r12 = BitVec.ofNat 64 10 → st'.pc = Host.addrOf (k + 1182) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf' : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have h : LanesBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads 6 2176 [] st.data := h
  have hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines (laneBlocks m0 2176 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks)) st.data := by
    have h1 := h.base.kept
    rwa [app_lanes] at h1
  have Z := zero_sizes hE threads
  have hrl : a.B.terms.rings.length = 1 := by obtain ⟨r, hr, -⟩ := hsh.ring; rw [hr]; rfl
  have hterms := terms_now hE h.base h.lanes.terms
  -- The words that the checks read.
  have e52 : wordOf st.data.dmem (fr m0 2352) 8 = a.nTerms := by
    obtain ⟨p, ⟨⟨cap, -, -, v16, -⟩, -⟩⟩ := h.lanes.rowsA
    have h1 : wordOf st.data.dmem (off (fr m0 2336) 16) 8 = _ := usize_word v16
    rw [← fr_off] at h1
    refine h1.trans ?_
    rw [Array.length_toList]
    exact Z.row
  have e60 : wordOf st.data.dmem (fr m0 2416) 8 = a.nTerms := h.lanes.nTerms.2
  have e49 : wordOf st.data.dmem (fr m0 2328) 8 = 10 := by
    have h1 : wordOf st.data.dmem (off (fr m0 2200) 128) 8 = _ := usize_word hterms.low
    rw [← fr_off] at h1
    exact h1.trans hsh.low
  have e44 : wordOf st.data.dmem (fr m0 2288) 8 = 1 := by
    have h1 : wordOf st.data.dmem (off (off (fr m0 2200) 72) 16) 8 = _ := usize_word hterms.rings.1.2.2.1
    rw [off_off, ← fr_off] at h1
    exact h1.trans hrl
  let wd : Nat → BitVec 64 := fun j ↦ BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 (2176 + 8 * j)) 8)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (List.replicate 12 0 ++ (List.range 31).map wd)
  have hA : WideAt m0 recFrame [] atR0 g := rfl
  have wself : ∀ j < 31, FrWord m0 (2176 + 8 * j) (wd j).toNat st.data := fun j hj ↦ frame_self H hAr hk (by omega) (by omega)
  have gw : ∀ j < 31, g (30 + j) = wd j := fun j hj ↦ by
    show (if 30 + j = 17 then _ else if 30 + j < 100 then (List.replicate 12 0 ++ (List.range 31).map wd).getD (30 + j - 18) 0 else _) = _
    rw [ite_eq_right (by omega), ite_eq_left (by omega), List.getD_append_right _ _ _ _ (by rw [List.length_replicate]; omega), List.length_replicate, show 30 + j - 18 - 12 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    rfl
  have c52 : g 52 = BitVec.ofNat 64 a.nTerms := (gw 22 (by decide)).trans (congrArg (BitVec.ofNat 64) e52)
  have c60 : g 60 = BitVec.ofNat 64 a.nTerms := (gw 30 (by decide)).trans (congrArg (BitVec.ofNat 64) e60)
  have c49 : g 49 = BitVec.ofNat 64 10 := (gw 19 (by decide)).trans (congrArg (BitVec.ofNat 64) e49)
  have c44 : g 44 = BitVec.ofNat 64 1 := (gw 14 (by decide)).trans (congrArg (BitVec.ofNat 64) e44)
  refine seg_walk H hS hp hk wR0 hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hpc (fun q hq ↦ .inl (List.mem_singleton.mp hq)) (fun w' hw' ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, trivial, trivial, rfl, trivial, trivial⟩ hr ⟨fun s1 hl _ ↦ ?_, fun s1 hl _ ↦ ?_, fun s1 hl _ ↦ ?_, fun s1 hl r1 ↦ ?_, fun s1 hl _ ↦ ?_, trivial⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw'
    have hj := List.mem_range.mp hj
    refine ⟨rfl, .inl ⟨rfl, Nat.le_add_left _ _, ?_⟩⟩
    have h1 := wself j hj
    rw [← gw j hj] at h1
    exact h1
  · refine absurd ((?_ : _ = false).symm.trans hl.2.1.1) (by decide)
    show (!CmpOp.apply .eq .W64 (g 52) (g 60)) = false
    have h64 : a.nTerms < 2 ^ 64 := e60 ▸ wordOf_lt _ _
    rw [c52, c60, eq_nat64 h64 h64, decide_eq_true rfl]
    rfl
  · refine absurd ((?_ : _ = false).symm.trans hl.2.1.1) (by decide)
    refine (congrArg (fun z ↦ CmpOp.apply .ult .W64 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 z) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 2) || CmpOp.apply .eq .W64 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 z) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 2)) c49).trans ?_
    decide +kernel
  · refine absurd ((?_ : _ = false).symm.trans hl.2.1.1) (by decide)
    refine (congrArg (fun z ↦ CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .mul .W64 z (BitVec.ofNat 64 176)) (BinOp.apply .mul .W64 z (BitVec.ofNat 64 176))) (BitVec.ofNat 64 0)) c44).trans ?_
    decide +kernel
  swap
  · refine absurd ((?_ : _ = true).symm.trans hl.2.1.1) (by decide)
    refine (congrArg (fun z ↦ CmpOp.apply .ult .W64 z (BitVec.ofNat 64 52405522936674862) || CmpOp.apply .eq .W64 z (BitVec.ofNat 64 52405522936674862)) c44).trans ?_
    decide +kernel
  obtain ⟨M1, w1, g1, -⟩ := seg_leaf H hAr hS hk hA ProverAsm.Whir.Rec.OpenFirst.extra_nil (fun _ hb ↦ hb) hl (f' := recFrame + 8) (o := 0) (lim := (0, 0, 8) :: limR0) rfl (by omega) (by decide +kernel) fun q hq ↦ .inl (by revert q; decide)
  have hdi : (reg s1.data .rdi).toNat = 176 := by
    rw [(g1 .rdi rfl).trans (congrArg (fun z ↦ BinOp.apply .mul .W64 z (BitVec.ofNat 64 176)) c44)]
    decide +kernel
  have h31 : ∀ j < 31, hasWord atR0 wR0.S3 0 (1168 + 8 * j + 8) (.var (30 + j)) = true := by decide +kernel
  have mv1 : Moves st.data.dmem s1.data.dmem (fr m0 2176) (fr m0 1168) 248 := moves_words (n := 31) fun j hj ↦ ⟨(wd j).toNat, by rw [← fr_off]; exact wself j hj, by
    have h1 : FrWord m0 (1168 + 8 * j) (g (30 + j)).toNat s1.data := w1 (h31 j hj)
    rw [← fr_off, ← gw j hj]
    exact h1⟩
  have x224 : FrWord m0 224 1 s1.data := by
    have h1 : FrWord m0 224 (g 44).toNat s1.data := w1 (o := 224) (v := .var 44) (by decide +kernel)
    rwa [c44] at h1
  have x560 : FrWord m0 560 a.nTerms s1.data := by
    have h1 : FrWord m0 560 (g 52).toNat s1.data := w1 (o := 560) (v := .var 52) (by decide +kernel)
    rwa [c52, nat64 (e60 ▸ wordOf_lt _ _)] at h1
  have x280 : FrWord m0 280 (wordOf s1.data.dmem (fr m0 1336) 8) s1.data := by
    have h1 : FrWord m0 280 (g 51).toNat s1.data := w1 (o := 280) (v := .var 51) (by decide +kernel)
    have h2 : FrWord m0 1336 (g 51).toNat s1.data := w1 (o := 1336) (v := .var 51) (by decide +kernel)
    exact word_copy h1 h2
  have x336 : FrWord m0 336 1024 s1.data := by
    have h1 : FrWord m0 336 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (g 49)) (BitVec.ofNat 64 63))).toNat s1.data := w1 (o := 336) (v := .bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.var 49)) (.lit 63))) (by decide +kernel)
    rw [c49] at h1
    have e : (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 10)) (BitVec.ofNat 64 63))).toNat = 1024 := by decide +kernel
    rwa [e] at h1
  refine alloc_mid halloc H hAr hSr (i := 1181) (by heavy_decide) (Mid.start M1.kept) hl.2.2.1 hl.2.2.2 r1 (n := 176) (by decide) hdi (g1 .rsi rfl)
    (fun s2 σ2 M2 p2 a2 k2 r2 stop ↦ refused s2 σ2 M2.kept p2 a2 ((k2 .r15 rfl).trans (g1 .r15 rfl)) (M2.frame.frWord x224 rfl (by decide)) r2 stop) fun s2 σ2 M2 p2 a2 al2 no2 k2 r2 ↦ ?_
  have mv : ∀ {o x : Nat}, FrWord m0 o x s1.data → o + 8 ≤ frN → FrWord m0 o x s2.data := fun hw ho ↦ M2.frame.frWord hw rfl ho
  have e12 : Eqs s1.data.dmem s2.data.dmem (fr m0 1168) 248 := M2.frame.fr (by decide) (by decide)
  have e1336 : wordOf s2.data.dmem (fr m0 1336) 8 = wordOf s1.data.dmem (fr m0 1336) 8 := (M2.frame.fr (n := 8) (by decide) (by decide)).word
  refine cont s2 σ2 (reg s2.data .rax) (by have := M1.trans_keep M2; rwa [List.append_nil] at this) (fun i hi ↦ (e12 i hi).trans (mv1 i hi)) ⟨mv x224 (by decide), mv x336 (by decide), by rw [e1336]; exact mv x280 (by decide), mv x560 (by decide)⟩ rfl a2 al2
    ((k2 .rbp rfl).trans ((g1 .rbp rfl).trans (gw 13 (by decide)))) ((k2 .r12 rfl).trans ((g1 .r12 rfl).trans c49)) p2 r2

end

#guard_axioms refused_return
#guard_axioms lanes_move

end

end ProverAsm.Whir.Rec.Zero
