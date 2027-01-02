module

public import ProverAsm.Whir.Rec.Zero.LiftedLanes
import all ProverAsm.Whir.Rec.Zero.LaneWalks
import ProverAsm.Whir.Rec.Zero.LayArith
public import ProverAsm.Whir.Rec.Zero.FoldedJob
public import ProverAsm.Whir.Rec.Weights.FoldCalls
import ProverAsm.Whir.Rec.Kit.ScalarHeld
import ProverAsm.Whir.Rec.Weights.FoldKit
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Whir.Rec.Weights.GlueChunks
import ProverAsm.Whir.Rec.OpenFirst.Mid8
import ProverAsm.Whir.Rec.Kit.WideWalk
import ProverAsm.Heavy

/-!
# From the weights of the lanes to the job of the folded lanes (x86-64)

`lane_vec`: from directive 1736 to 1895: the vector of the lanes is allocated and filled. `lay_lanes`: to directive 1930 (`AtFolding`): the output is allocated, the closure and the chain of pointers are laid out.
`lifted_folding`: the whole stretch from directive 1725. Each refused allocation ends at `handle_error`.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Whir.Open (itAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverX64V3Clmul.DropGlue ProverX64V3Clmul.DropGlue.Fields
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)
open ProverX64V3Clmul.Mle.EqTab (EqTabPre EqTabPost)

set_option linter.unusedSectionVars false

public section

theorem div_lanes : recCode[1754]? = some (divDir .W32 .rbp) := by heavy_decide

/-- The values of the walks, for the logarithm `v` of a lane's length. -/
theorem len_eval : ∀ v < 25, 10 ≤ v → CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 (2 ^ v)) (BitVec.ofNat 64 7)) (BitVec.ofNat 64 0) = true ∧
    BinOp.apply .shl .W64 (BitVec.ofNat 64 (2 ^ v)) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (8 * (2 * 2 ^ v)) ∧ BinOp.apply .mul .W64 (BitVec.ofNat 64 (2 ^ v)) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * 2 ^ v) ∧
    BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 ^ v)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (2 ^ v / 8) := by decide +kernel

/-- The smaller of 64 and `n`, and the code's test of the vector's size. -/
theorem min_eval : ∀ n < 65, (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 64) (BitVec.ofNat 64 n) = true then BitVec.ofNat 64 64 else BitVec.ofNat 64 n) = BitVec.ofNat 64 n ∧
    (CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 230584300921369395) || CmpOp.apply .eq .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 230584300921369395)) = true := by decide +kernel

theorem app_last {α : Type} (x y z t : α) (A : List α) : [x, y, z, t] ++ A = [x, y, z] ++ [t] ++ A := rfl

section
variable [Host] {rt : Runtime} {S Sr Se Sc : Nat} {σ σ' σ2 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m m' : MachineData} {lines l2 : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {k threads : Nat} {st s0 : MachineState} {R : MachineState → Prop} {X X' own2 own' : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} {w g b v : BitVec 64}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Cut'" => LaneCut rt S σ T pool wp tb cell sc a m0

/-- The stack's `Vec` in the frame. -/
theorem stack_words (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (h : Cut' σ' lines pb sp threads w X m) : FrWord m0 1176 a.stackBuf.toNat m ∧ FrWord m0 1184 a.stack.length m := by
  obtain ⟨⟨cap, -, x8, x16, -⟩, -⟩ := hE.pre.2.2.2.2.2.2.2.2.2.2.1
  have h8 := (h.lanes.stack.sub (o := 8) (k := 8) (by decide)).usize x8
  have h16 := (h.lanes.stack.sub (o := 16) (k := 8) (by decide)).usize x16
  rw [← fr_off] at h8 h16
  exact ⟨ProverAsm.Bus.X64.wordAt_of_usizeAt h8, ProverAsm.Bus.X64.wordAt_of_usizeAt h16⟩

/-- A lane's weight. -/
theorem weight_at (Z : ZeroSizes a threads) {d : DataMem} (h : EsAt d b (laneWeights a threads).toList) : ∀ l < 64, EAt d (off b (24 * l)) ((laneWeights a threads).getD l 0) := fun l hl ↦ by
  have hs : (laneWeights a threads).size = 64 := by
    unfold laneWeights
    rw [ProverAsm.Mle.eqTable_size, Z.rs]
    rfl
  have h1 : (laneWeights a threads).toList[l]? = some ((laneWeights a threads).getD l 0) := by
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega), Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
  exact (es_get h h1).1

/-- A refused allocation with the alignment in R14. -/
theorem lanes_refused {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k) {own : List (BitVec 64 × Nat)} (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines own st.data)
    (r14 : reg st.data .r14 = BitVec.ofNat 64 8) (hpc : st.pc = Host.addrOf (k + 1764) ∨ st.pc = Host.addrOf (k + 8433)) (hr : Reaches s0 st) (stop : ∀ st', Reaches s0 st' → RefusedExit st' → R st') : Eventually (step1 Host.exe) R st := by
  rcases hpc with hpc | hpc
  · exact refused8 H hS hp hk wFE1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl r14 rfl rfl hpc hr stop
  · exact refused8 H hS hp hk wFE2 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl r14 rfl rfl hpc hr stop

/-- **From the vector's allocation to its last element** (directives 1777 to 1895). -/
theorem vec_fill (hp : Placed recCode k) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S) {own1 : List (BitVec 64 × Nat)} {d1 : DataMem} {n N z : Nat} {sb : BitVec 64} {wt : Nat → E}
    (hM : Mid rt S σ T pool wp tb cell sc taken a.ps m0 d1 own1 recFrame σ' lines ((v, 40 * n) :: own1) L st.data) (hv1 : (v, 40 * n) ∉ own1) (h0 : v ≠ 0) (hw : (b, 24 * 64) ∈ own1) (hwt : ∀ l < n, EAt d1 (off b (24 * l)) (wt l)) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (hz : 10 ≤ z) (hz' : z < 25) (hN : N = 2 ^ z) (rax : reg st.data .rax = v) (r13 : reg st.data .r13 = BitVec.ofNat 64 n) (rbp : reg st.data .rbp = BitVec.ofNat 64 N) (r12 : reg st.data .r12 = sb) (r15 : reg st.data .r15 = b) (hpc : st.pc = Host.addrOf (k + 1777)) (hr : Reaches s0 st)
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc taken a.ps m0 d1 own1 recFrame σ' lines ((v, 40 * n) :: own1) L st'.data → LanesDone v sb n N wt k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf' : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨-, e2, e3, e4⟩ := len_eval z hz' hz
  rw [← hN] at e2 e3 e4
  have hN64 : N < 2 ^ 64 := hN ▸ Nat.pow_lt_pow_right (by decide) (by omega)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [v, BitVec.ofNat 64 n, BitVec.ofNat 64 N]
  have hA : WideAt m0 recFrame [] atF3 g := rfl
  have h1n : ∀ {c : Bool}, (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1)) = c → (c = true ↔ n ≠ 1) := fun h ↦ by
    rw [eq_nat64 (by omega) (by decide)] at h
    rw [← h, Bool.not_eq_true', decide_eq_false_iff_not]
  refine seg_walk H hS hp hM.kept wF3 hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hpc (fun q hq ↦ ?_) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ hr ⟨fun s1 hl _ ↦ ?_, fun s1 hl r1 ↦ ?_, fun s1 hl r1 ↦ ?_, trivial⟩
  · simp only [atF3, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rax)
    · exact .inr (.inr r13)
    · exact .inr (.inr rbp)
  · exact absurd ((and_self64 v).symm.trans ((is_eq hl.2.1.1).mpr rfl)) h0
  · have hne : n ≠ 1 := (h1n hl.2.1.1).mp rfl
    obtain ⟨M1, -, g1, -⟩ := seg_leaf H hAr hS hM.kept hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hM.sub hl (f' := recFrame) (o := 8) (lim := []) rfl (by omega) (by decide +kernel) fun q hq ↦ absurd hq List.not_mem_nil
    have M := hM.trans_keep M1
    rw [show frOf [] = [] from rfl, List.append_nil] at M
    have o0 : ∀ x : BitVec 64, x = off x (24 * 0) := fun x ↦ (BitVec.add_zero x).symm
    refine lanes_loop (i := 0) (u := n / 2) H hAr hS hp List.mem_cons_self hv1 hw (by omega) hwt hN64 (by omega) cont (by omega) (by omega) M hl.2.2 r1 ⟨(g1 .rbx rfl).trans (r15.trans (o0 b)), (g1 .r8 rfl).trans ?_, g1 .rsi rfl, (g1 .r11 rfl).trans (r12.trans ?_)⟩
      ⟨(g1 .rdi rfl).trans (even_eval n (by omega)), (g1 .r9 rfl).trans e2, (g1 .r10 rfl).trans e3, (g1 .rdx rfl).trans e4, g1 .rax rfl⟩ ⟨(g1 .r15 rfl).trans r15, g1 .rcx rfl, (g1 .r12 rfl).trans r12, g1 .rbp rfl⟩ fun l h ↦ absurd h (Nat.not_lt_zero _)
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 72) v = v + BitVec.ofNat 64 72
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · rw [Nat.zero_mul]
      exact (BitVec.add_zero sb).symm
  · have he : n = 1 := Classical.byContradiction fun h ↦ absurd ((h1n hl.2.1.1).mpr h) (by decide)
    obtain ⟨M1, -, g1, -⟩ := seg_leaf H hAr hS hM.kept hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hM.sub hl (f' := recFrame) (o := 8) (lim := []) rfl (by omega) (by decide +kernel) fun q hq ↦ absurd hq List.not_mem_nil
    have M := hM.trans_keep M1
    rw [show frOf [] = [] from rfl, List.append_nil] at M
    exact lane_last H hAr hS hp List.mem_cons_self hv1 hw (by omega) hwt (i := 0) (by omega) M hl.2.2 r1 (g1 .rsi rfl) ((g1 .r15 rfl).trans r15) (g1 .rcx rfl) ((g1 .r12 rfl).trans r12) (g1 .rbp rfl) ((g1 .rdx rfl).trans e4) (g1 .rax rfl) hN64
      (fun l h ↦ absurd h (Nat.not_lt_zero _)) cont

/-- **From directive 1736 to 1895**: the vector of the lanes, at `v`, or the end of a refused allocation. -/
theorem lane_vec (hp : Placed recCode k) (halloc : RustAllocSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hsh : TermsShape a.μ a.B.terms)
    (h : Cut' σ' lines pb sp threads w [(w, 24 * 2 ^ a.laneVars), (b, 24 * 64)] st.data) (hg : FrWords m0 1680 [64, b.toNat, 64] st.data) (hvb : VecEAt st.data.dmem (fr m0 1680) b (laneWeights a threads).toList)
    (hpc : st.pc = Host.addrOf (k + 1736)) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ2 v, Cut' σ2 lines pb sp threads w [(v, 40 * a.nLanes), (w, 24 * 2 ^ a.laneVars), (b, 24 * 64)] st'.data → FrWords m0 1680 [64, b.toNat, 64] st'.data → VecEAt st'.data.dmem (fr m0 1680) b (laneWeights a threads).toList → v ≠ 0 → v.toNat % 8 = 0 →
      LanesDone v a.stackBuf a.nLanes (2 ^ a.laneVars) (fun l ↦ (laneWeights a threads).getD l 0) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf' : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have Z := zero_sizes hE threads
  obtain ⟨z1, z2, -⟩ := Z.mu
  obtain ⟨-, -, sl, l1, l64⟩ := stack_now hE h.base
  obtain ⟨t8, t16⟩ := stack_words hE h
  obtain ⟨y0, y8, y16⟩ := frWords3 hg
  obtain ⟨e1, -⟩ := len_eval a.laneVars (by omega) z1
  have hN24 : 2 ^ a.laneVars ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) z2
  have hN0 : 0 < 2 ^ a.laneVars := Nat.two_pow_pos _
  have hlen : a.stack.length < 2 ^ 32 := by
    rw [sl]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul l64 hN24) (by decide)
  obtain ⟨m1, m2⟩ := min_eval a.nLanes (by omega)
  have w1400 : FrWord m0 1400 (2 ^ a.laneVars) st.data := h.lanes.block
  obtain ⟨O, eO⟩ : ∃ O, O = laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks) := ⟨_, rfl⟩
  have hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines ((w, 24 * 2 ^ a.laneVars) :: (b, 24 * 64) :: O) st.data := by rw [eO, app_two]; exact h.base.kept
  have hbO : (b, 24 * 64) ∈ (w, 24 * 2 ^ a.laneVars) :: (b, 24 * 64) :: O := List.mem_cons_of_mem _ List.mem_cons_self
  let g1 := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (2 ^ a.laneVars), a.stackBuf, BitVec.ofNat 64 a.stack.length, b, BitVec.ofNat 64 64]
  have hA : WideAt m0 recFrame [] atF2 g1 := rfl
  refine seg_walk H hS hp hk wF2 hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hpc (fun q hq ↦ .inl (List.mem_singleton.mp hq)) (fun w' hw' ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, trivial, trivial, trivial, trivial⟩ hr ⟨fun s1 hl _ ↦ ?_, fun s1 hl _ ↦ ?_, fun s1 hl r1 ↦ ?_, fun s1 hl _ ↦ ?_, trivial⟩
  · simp only [atF2, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, by show FrWord m0 1400 (BitVec.ofNat 64 _).toNat st.data; rw [nat64 (by omega)]; exact w1400⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, t8⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, by show FrWord m0 1184 (BitVec.ofNat 64 _).toNat st.data; rw [nat64 (by omega)]; exact t16⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, y8⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, y16⟩⟩
  · exact absurd ((congrArg (!·) e1).symm.trans hl.2.1.1) (by decide)
  · have h1 := (and_self64 _).symm.trans ((is_eq hl.2.1.1).mpr rfl)
    have h2 := congrArg BitVec.toNat (show BitVec.ofNat 64 (2 ^ a.laneVars) = BitVec.ofNat 64 0 from h1)
    rw [nat64 (by omega), nat64 (by decide)] at h2
    omega
  swap
  · exact absurd ((short_true hlen (by omega)).symm.trans hl.2.1.1) (by decide)
  obtain ⟨M1, -, rg1, -⟩ := seg_leaf H hAr hS hk hA ProverAsm.Whir.Rec.OpenFirst.extra_nil (fun _ hb ↦ hb) hl (f' := recFrame) (o := 8) (lim := []) rfl (by omega) (by decide +kernel) fun q hq ↦ absurd hq List.not_mem_nil
  obtain ⟨d1, d2⟩ := div_nat (w := .W32) (x := a.stack.length) (y := 2 ^ a.laneVars) (.inl rfl) hlen (by show _ < 2 ^ 32; omega)
  rw [sl, Nat.mul_div_cancel _ hN0] at d1
  refine div_rem hp (.inl rfl) (i := 1754) (r := .rbp) div_lanes hl.2.2 (rg1 .rdx rfl) (fun hx ↦ ?_) r1 fun s2 p2 c2 f2 k2 sp2 a2 _ r2 ↦ ?_
  · rw [show reg s1.data .rbp = BitVec.ofNat 64 (2 ^ a.laneVars) from rg1 .rbp rfl] at hx
    have h1 := low_nat (w := .W32) (x := 2 ^ a.laneVars) (by show _ < 2 ^ 32; omega) (.inl rfl)
    rw [hx] at h1
    have h3 : (0 : BitVec (Width.bits .W32)).toNat = 0 := BitVec.toNat_zero
    omega
  rw [show reg s1.data .rax = BitVec.ofNat 64 a.stack.length from rg1 .rax rfl, show reg s1.data .rbp = BitVec.ofNat 64 (2 ^ a.laneVars) from rg1 .rbp rfl, sl, d1] at a2
  have M2 := M1.still H (by omega) c2 f2 sp2
  have kp : ∀ r, r ≠ .rax → r ≠ .rdx → ∀ {y : Sym}, wF2.S2.reg r = some y → reg s2.data r = y.eval (atF2.envAt k g1 st.data) := fun r h1 h2 _ hy ↦ (k2 r h1 h2).trans (rg1 r hy)
  let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 a.nLanes, BitVec.ofNat 64 64]
  have hA2 : WideAt m0 recFrame [] atF2d g2 := rfl
  have ez := (congrArg (fun z ↦ BinOp.apply .add .W64 (BinOp.apply .mul .W64 z (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 z (BitVec.ofNat 64 8)) (BitVec.ofNat 64 4))) m1).trans (bytes40 _)
  refine seg_walk H hS hp M2.kept wF2d hA2 ProverAsm.Whir.Rec.OpenFirst.extra_nil p2 (fun q hq ↦ ?_) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, rfl, trivial, trivial⟩ r2 ⟨fun s3 hl3 _ ↦ ?_, fun s3 hl3 r3 ↦ ?_, fun s3 hl3 _ ↦ ?_, trivial⟩
  · simp only [atF2d, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr a2)
    · exact .inr (.inr (kp .rcx (by decide) (by decide) rfl))
  · refine absurd ((?_ : _ = false).symm.trans hl3.2.1.1) (by decide)
    refine (congrArg (fun z ↦ CmpOp.apply .eq .W64 (BinOp.apply .and .W64 z z) (BitVec.ofNat 64 0)) m1).trans ?_
    rw [and_self64, eq_nat64 (by omega) (by decide), decide_eq_false_iff_not]
    omega
  swap
  · refine absurd ((?_ : _ = true).symm.trans hl3.2.1.1) (by decide)
    exact (congrArg (fun z ↦ CmpOp.apply .ult .W64 z (BitVec.ofNat 64 230584300921369395) || CmpOp.apply .eq .W64 z (BitVec.ofNat 64 230584300921369395)) m1).trans m2
  obtain ⟨M3, -, rg3, -⟩ := seg_leaf H hAr hS M2.kept hA2 ProverAsm.Whir.Rec.OpenFirst.extra_nil M2.sub hl3 (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8)]) rfl (by omega) (by decide +kernel) fun q hq ↦ .inl (by revert q; decide)
  refine alloc_mid halloc H hAr hSr (i := 1776) (by heavy_decide) (M2.trans_keep M3) hl3.2.2.1 hl3.2.2.2 r3 (n := 40 * a.nLanes) (by omega) (by rw [(rg3 .rdi rfl).trans ez, nat64 (by omega)]) (rg3 .rsi rfl)
    (fun s4 σ4 M4 p4 a4 k4 r4 stop4 ↦ ?_) fun s4 σ4 M4 p4 a4 al4 no4 k4 r4 ↦ ?_
  · -- The allocation was refused.
    let g4 := gv s4.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, reg s4.data .r13, reg s4.data .rbp]
    have hA4 : WideAt m0 recFrame [] atF3 g4 := rfl
    refine seg_walk H hS hp M4.kept wF3 hA4 ProverAsm.Whir.Rec.OpenFirst.extra_nil p4 (fun q hq ↦ ?_) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ (.refl _) ⟨fun s5 hl5 r5 ↦ ?_, fun s5 hl5 _ ↦ ?_, fun s5 hl5 _ ↦ ?_, trivial⟩
    · simp only [atF3, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr a4)
      · exact .inr (.inr rfl)
      · exact .inr (.inr rfl)
    · obtain ⟨M5, -, rg5, -⟩ := seg_leaf H hAr hS M4.kept hA4 ProverAsm.Whir.Rec.OpenFirst.extra_nil (fun _ hb ↦ hb) hl5 (f' := recFrame) (o := 8) (lim := []) rfl (by omega) (by decide +kernel) fun q hq ↦ absurd hq List.not_mem_nil
      exact lanes_refused H hS hp M5.kept ((rg5 .r14 rfl).trans ((k4 .r14 rfl).trans (rg3 .r14 rfl))) (.inl hl5.2.2) r5 fun st' h1 h2 ↦ stop st' (stop4 st' h1 h2)
    · exact absurd (show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (0 : BitVec 64) 0) (BitVec.ofNat 64 0) = false from hl5.2.1.2.1) (by decide)
    · exact absurd (show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (0 : BitVec 64) 0) (BitVec.ofNat 64 0) = false from hl5.2.1.2.1) (by decide)
  have hwt := weight_at Z hvb.2
  refine vec_fill (z := a.laneVars) hp hE hI htb hS M4 no4 a4 hbO (fun l hl ↦ hwt l (by omega)) l1 l64 z1 (by omega) rfl rfl ((k4 .r13 rfl).trans ((rg3 .r13 rfl).trans m1)) ((k4 .rbp rfl).trans ((rg3 .rbp rfl).trans (kp .rbp (by decide) (by decide) rfl)))
    ((k4 .r12 rfl).trans ((rg3 .r12 rfl).trans (kp .r12 (by decide) (by decide) rfl))) ((k4 .r15 rfl).trans ((rg3 .r15 rfl).trans (kp .r15 (by decide) (by decide) rfl))) p4 r4 fun s5 M5 hD5 r5 ↦ ?_
  have hsz : (laneWeights a threads).toList.length = 64 := by
    unfold laneWeights
    rw [Array.length_toList, ProverAsm.Mle.eqTable_size, Z.rs]
    rfl
  exact cont s5 σ4 (reg s4.data .rax) (h.keep Z hsh M5 (by rw [eO]; exact app_three _ _ _ _ _) (fun c hc ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (eO ▸ hc))) List.mem_cons_self (by decide +kernel) (by decide))
    (words3 (M5.word y0 (by decide) (by decide)) (M5.word y8 (by decide) (by decide)) (M5.word y16 (by decide) (by decide)))
    ⟨(M5.frame.fr (by decide) (by decide)).vec hvb.1, (Eqs.ofOwn M5.same (.inr ⟨_, hbO, rfl, by rw [hsz]⟩)).es hvb.2⟩ a4 al4 hD5 r5

/-- **From directive 1895 to 1930**: the output and the job's layout, or the end of a refused allocation. RAX is the address of `IN_TASK`. -/
theorem lay_lanes (hp : Placed recCode k) (halloc : RustAllocSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hsh : TermsShape a.μ a.B.terms)
    (h : Cut' σ' lines pb sp threads w [(v, 40 * a.nLanes), (w, 24 * 2 ^ a.laneVars), (b, 24 * 64)] st.data) (hg : FrWords m0 1680 [64, b.toNat, 64] st.data) (hvb : VecEAt st.data.dmem (fr m0 1680) b (laneWeights a threads).toList) (h0 : v ≠ 0) (h8 : v.toNat % 8 = 0)
    (hD : LanesDone v a.stackBuf a.nLanes (2 ^ a.laneVars) (fun l ↦ (laneWeights a threads).getD l 0) k st) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ2, AtFolding rt S σ T pool wp tb cell sc a m0 σ2 lines pb sp threads w v st'.data → reg st'.data .rax = itAt tb → st'.pc = Host.addrOf (k + 1930) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf' : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have Z := zero_sizes hE threads
  obtain ⟨z1, z2, -⟩ := Z.mu
  obtain ⟨-, -, -, l1, l64⟩ := stack_now hE h.base
  obtain ⟨y0, y8, y16⟩ := frWords3 hg
  obtain ⟨hpc, rax, rcx, rbp, hL⟩ := hD
  have hN24 : 2 ^ a.laneVars ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) z2
  have hN0 : 0 < 2 ^ a.laneVars := Nat.two_pow_pos _
  have w536 : FrWord m0 536 ((2 ^ 63 - 1) / 24) st.data := h.base.words (536, _) (by simp [zeroWords1])
  obtain ⟨O, eO⟩ : ∃ O, O = laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks) := ⟨_, rfl⟩
  have hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines ((v, 40 * a.nLanes) :: (w, 24 * 2 ^ a.laneVars) :: (b, 24 * 64) :: O) st.data := by rw [eO, app_three]; exact h.base.kept
  let g1 := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 a.nLanes, v, BitVec.ofNat 64 (2 ^ a.laneVars), BitVec.ofNat 64 ((2 ^ 63 - 1) / 24)]
  have hA : WideAt m0 recFrame [] atF6 g1 := rfl
  have ez := bytes24 (2 ^ a.laneVars)
  refine seg_walk H hS hp hk wF6 hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hpc (fun q hq ↦ ?_) (fun w' hw' ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, trivial, rfl, trivial⟩ hr ⟨fun s1 hl _ ↦ ?_, fun s1 hl _ ↦ ?_, fun s1 hl r1 ↦ ?_, trivial⟩
  · simp only [atF6, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rax)
    · exact .inr (.inr rcx)
    · exact .inr (.inr rbp)
  · obtain rfl := List.mem_singleton.mp hw'
    exact ⟨rfl, .inl ⟨rfl, by decide, by show FrWord m0 536 (BitVec.ofNat 64 _).toNat st.data; rw [nat64 (by decide)]; exact w536⟩⟩
  · refine absurd ((?_ : _ = false).symm.trans hl.2.1.1) (by decide)
    refine (?_ : (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 (2 ^ a.laneVars)) (BitVec.ofNat 64 ((2 ^ 63 - 1) / 24)) && !CmpOp.apply .eq .W64 (BitVec.ofNat 64 (2 ^ a.laneVars)) (BitVec.ofNat 64 ((2 ^ 63 - 1) / 24))) = false)
    rw [ult_nat64 (by omega) (by decide), decide_eq_true (by omega)]
    rfl
  · refine absurd ((?_ : _ = false).symm.trans hl.2.1.1) (by decide)
    refine (congrArg (fun z ↦ CmpOp.apply .eq .W64 (BinOp.apply .and .W64 z z) (BitVec.ofNat 64 0)) ez).trans ?_
    rw [and_self64, eq_nat64 (by omega) (by decide), decide_eq_false_iff_not]
    omega
  obtain ⟨M1, w1, rg1, q1⟩ := seg_leaf H hAr hS hk hA ProverAsm.Whir.Rec.OpenFirst.extra_nil (fun _ hb ↦ hb) hl (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8), (0, 968, 992)]) rfl (by omega) (by decide +kernel) fun q hq ↦ .inl (by revert q; decide)
  have x0 : FrWord m0 960 a.nLanes s1.data := by
    have h1 : FrWord m0 960 (BitVec.ofNat 64 a.nLanes).toNat s1.data := w1 (o := 960) (v := .var 18) (by decide +kernel)
    rwa [nat64 (by omega)] at h1
  have x8 : FrWord m0 968 v.toNat s1.data := w1 (o := 968) (v := .var 19) (by decide +kernel)
  have x16 : FrWord m0 976 a.nLanes s1.data := by
    have h1 : FrWord m0 976 (BitVec.ofNat 64 a.nLanes).toNat s1.data := w1 (o := 976) (v := .var 18) (by decide +kernel)
    rwa [nat64 (by omega)] at h1
  refine alloc_mid halloc H hAr hSr (i := 1909) (by heavy_decide) (Mid.start M1.kept) hl.2.2.1 hl.2.2.2 r1 (n := 24 * 2 ^ a.laneVars) (by omega) (by rw [(rg1 .rdi rfl).trans ez, nat64 (by omega)]) (rg1 .rsi rfl)
    (fun s2 σ2 M2 p2 a2 k2 r2 stop2 ↦ ?_) fun s2 σ2 M2 p2 a2 al2 no2 k2 r2 ↦ ?_
  · -- The allocation was refused.
    let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, reg s2.data .rbp, BitVec.ofNat 64 (wordOf s2.data.dmem (fr m0 8) 8)]
    have hA2 : WideAt m0 recFrame [] atF7 g2 := rfl
    refine seg_walk H hS hp M2.kept wF7 hA2 ProverAsm.Whir.Rec.OpenFirst.extra_nil p2 (fun q hq ↦ ?_) (fun w' hw' ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, trivial, trivial⟩ (.refl _) ⟨fun s3 hl3 r3 ↦ ?_, fun s3 hl3 _ ↦ ?_, trivial⟩
    · simp only [atF7, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr a2)
      · exact .inr (.inr rfl)
      · exact .inr (.inl ⟨3136, rfl, (k2 .r15 rfl).trans (q1 .r15 (o := 3136) rfl)⟩)
    · obtain rfl := List.mem_singleton.mp hw'
      exact ⟨rfl, .inl ⟨rfl, by decide, frame_self H hAr M2.kept (by omega) (o := 8) (by decide)⟩⟩
    · obtain ⟨M3, -, rg3, -⟩ := seg_leaf H hAr hS M2.kept hA2 ProverAsm.Whir.Rec.OpenFirst.extra_nil (fun _ hb ↦ hb) hl3 (f' := recFrame) (o := 8) (lim := []) rfl (by omega) (by decide +kernel) fun q hq ↦ absurd hq List.not_mem_nil
      exact lanes_refused H hS hp M3.kept ((rg3 .r14 rfl).trans ((k2 .r14 rfl).trans (rg1 .r14 rfl))) (.inr hl3.2.2) r3 fun st' h1 h2 ↦ stop st' (stop2 st' h1 h2)
    · exact absurd (show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (0 : BitVec 64) 0) (BitVec.ofNat 64 0) = false from hl3.2.1.1) (by decide)
  have w8 : FrWord m0 8 (itAt tb).toNat s2.data := (M1.trans_keep M2).word (h.more (8, (itAt tb).toNat) (show _ ∈ zeroWords2 a tb from List.mem_cons_self)) (by decide) (by decide)
  let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg s2.data .rax, BitVec.ofNat 64 (2 ^ a.laneVars), itAt tb]
  have hA2 : WideAt m0 recFrame [] atF7 g2 := rfl
  refine seg_walk H hS hp M2.kept wF7 hA2 ProverAsm.Whir.Rec.OpenFirst.extra_nil p2 (fun q hq ↦ ?_) (fun w' hw' ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, trivial, trivial⟩ r2 ⟨fun s3 hl3 _ ↦ ?_, fun s3 hl3 r3 ↦ ?_, trivial⟩
  · simp only [atF7, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rfl)
    · exact .inr (.inr ((k2 .rbp rfl).trans (rg1 .rbp rfl)))
    · exact .inr (.inl ⟨3136, rfl, (k2 .r15 rfl).trans (q1 .r15 (o := 3136) rfl)⟩)
  · obtain rfl := List.mem_singleton.mp hw'
    exact ⟨rfl, .inl ⟨rfl, by decide, w8⟩⟩
  · exact absurd ((and_self64 _).symm.trans ((is_eq hl3.2.1.1).mpr rfl)) a2
  obtain ⟨M3, w3, rg3, q3⟩ := seg_leaf H hAr hS M2.kept hA2 ProverAsm.Whir.Rec.OpenFirst.extra_nil M2.sub hl3 (f' := recFrame) (o := 8) (lim := [(0, 144, 152), (0, 296, 304), (0, 408, 424), (0, 760, 768), (0, 3144, 3168)]) rfl (by omega) (by decide +kernel) fun q hq ↦ .inl (by revert q; decide)
  have M := M1.trans_keep (M2.trans_keep M3)
  have pw3 : ∀ {o q : Nat}, hasWord atF7 wF7.S1 0 (o + 8) (.ptr 0 ((q + 8 : Nat) : Int)) = true → FrWord m0 o (frA m0 q) s3.data := fun h ↦ by have := w3 h; rwa [wide_ptr hA2 _] at this
  have e12 : reg s3.data .r12 = reg s2.data .rax := rg3 .r12 rfl
  have mv : ∀ {o x : Nat}, FrWord m0 o x s1.data → clear (frOf [(0, 144, 152), (0, 296, 304), (0, 408, 424), (0, 760, 768), (0, 3144, 3168)]) o = true → o + 8 ≤ frN → FrWord m0 o x s3.data := fun hw hc ho ↦
    M3.frame.frWord (M2.frame.frWord hw rfl ho) hc ho
  have hg3 : FrWords m0 1680 [64, b.toNat, 64] s3.data := words3 (M.word y0 (by decide) (by decide)) (M.word y8 (by decide) (by decide)) (M.word y16 (by decide) (by decide))
  have hb1 : blkAt s3.data.dmem (fr m0 1680) 24 = [(b, 24 * 64)] := by
    obtain ⟨z0, z8, -⟩ := frWords3 hg3
    unfold blkAt
    rw [z0.2, ite_eq_right (by decide), ← fr_off, z8.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hc := h.keep Z hsh M (X' := [(reg s2.data .rax, 24 * 2 ^ a.laneVars), (v, 40 * a.nLanes), (w, 24 * 2 ^ a.laneVars), (b, 24 * 64)]) (by rw [eO]; exact app_four _ _ _ _ _ _) (fun c hc ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (eO ▸ hc))))
    (List.mem_cons_of_mem _ List.mem_cons_self) (by decide +kernel) (by decide)
  have hsz : (laneWeights a threads).toList.length = 64 := by
    unfold laneWeights
    rw [Array.length_toList, ProverAsm.Mle.eqTable_size, Z.rs]
    rfl
  have hvh : Held ((v, 40 * a.nLanes) :: (w, 24 * 2 ^ a.laneVars) :: (b, 24 * 64) :: O) v (40 * a.nLanes) := .inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩
  have hbh : Held ((v, 40 * a.nLanes) :: (w, 24 * 2 ^ a.laneVars) :: (b, 24 * 64) :: O) b (24 * (laneWeights a threads).toList.length) := .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, by rw [hsz]⟩
  refine cont s3 σ2 ?_ (rg3 .rax rfl) hl3.2.2 r3
  exact {
    base := by rw [e12, hb1, ← app_last]; exact hc.base
    more := hc.more
    lanes := hc.lanes
    rs := hc.rs
    lifted := hc.lifted
    r12 := by rw [e12]; exact ⟨a2, al2⟩
    weights := ⟨b, (M.frame.fr (by decide) (by decide)).vec hvb.1, (Eqs.ofOwn M.same hbh).es hvb.2⟩
    vec := ⟨words3 (mv x0 (by decide) (by decide)) (mv x8 (by decide) (by decide)) (mv x16 (by decide) (by decide)), h0, h8⟩
    rbp := rg3 .rbp rfl
    r15 := q3 .r15 (o := 3136) rfl
    laneVec := fun l hl ↦ (hL l hl).keep ((Eqs.ofOwn M.same hvh).sub (by omega))
    closure := ⟨pw3 (o := 136) (q := 960) (by decide +kernel), pw3 (o := 752) (q := 136) (by decide +kernel)⟩
    chain := by
      rw [e12]
      refine ⟨words3 (w3 (o := 3136) (v := .var 18) (by decide +kernel)) (w3 (o := 3144) (v := .lit 512) (by decide +kernel)) ?_, words2 (pw3 (o := 400) (q := 752) (by decide +kernel)) (pw3 (o := 408) (q := 3136) (by decide +kernel)), pw3 (o := 288) (q := 400) (by decide +kernel)⟩
      have h1 : FrWord m0 3152 (BitVec.ofNat 64 (2 ^ a.laneVars)).toNat s3.data := w3 (o := 3152) (v := .var 19) (by decide +kernel)
      rwa [nat64 (by omega)] at h1 }

/-- **From directive 1725 to 1930**: from the lifted weight to the layout of the folded lanes' job, or a refused allocation ends the run. RAX is the address of `IN_TASK`. -/
theorem lifted_folding (hp : Placed recCode k) (halloc : RustAllocSpec rt Sr) (hfree : FreeSpec rt Sr) (hrf : ringFolds.Spec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S)
    (hspec : ∀ X S σ lines D r, SpecOrAbort (Kraken.label! eqTableL) (EqTabPre rt S Sc σ X lines D r) (EqTabPost rt S σ X lines D r)) (hSe : Se + (recFrame + 8) ≤ S) (hSc : 160 ≤ Sc)
    (hstk : ProverX64V3Clmul.Mle.EqTab.frameSize + ProverX64V3Clmul.Mle.FillTab.stackFor 6 Sc ≤ Se) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hsh : TermsShape a.μ a.B.terms)
    (h : AtLifted rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads w g st.data) (hpc : st.pc = Host.addrOf (k + 1725)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 1930) ∧ (∃ σ2 l2 v, AtFolding rt S σ T pool wp tb cell sc a m0 σ2 l2 pb sp threads w v st'.data) ∧ reg st'.data .rax = itAt tb ∧ Reaches s0 st') ∨ StageStop (recStage k) s0 st') st :=
  lifted_drop hp hfree hrf hSr hE hI htb hsh h hpc hr fun _ _ h1 p1 r1 ↦ lane_weights hp hspec hSe hSc hstk hE hI htb hsh h1 p1 r1 (fun _ h ↦ .inr h) fun _ _ l2 _ h2 g2 v2 p2 r2 ↦
    lane_vec hp halloc hSr hE hI htb hsh h2 g2 v2 p2 r2 (fun _ h ↦ .inr h) fun _ _ v h3 g3 v3 n3 a3 hD r3 ↦ lay_lanes hp halloc hSr hE hI htb hsh h3 g3 v3 n3 a3 hD r3 (fun _ h ↦ .inr h) fun _ σ4 h4 x4 p4 r4 ↦
      .done _ (.inl ⟨p4, ⟨σ4, l2, v, h4⟩, x4, r4⟩)

end

#guard_axioms lane_vec
#guard_axioms lay_lanes
#guard_axioms lifted_folding

end

end ProverAsm.Whir.Rec.Zero
