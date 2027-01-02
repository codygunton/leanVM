module

public import ProverAsm.Bus.X64.Products.Frame
import ProverAsm.Bus.X64.Products.Two.ChalCuts
import all ProverAsm.Bus.X64.Products.Two.ChalCuts
import ProverAsm.Bus.X64.Products.Two.Runs
import all ProverAsm.Bus.X64.Products.Two.Runs
import ProverAsm.Bus.X64.Products.Two.RunsFacts
import all ProverAsm.Bus.X64.Products.Two.RunsFacts
import ProverAsm.Bus.X64.Products.Two.RunsCuts
import all ProverAsm.Bus.X64.Products.Two.RunsCuts
import ProverAsm.Bus.X64.Products.Two.Take
import all ProverAsm.Bus.X64.Products.Two.Take
import ProverAsm.Bus.X64.Products.Two.Pad
import all ProverAsm.Bus.X64.Products.Two.Pad
import ProverAsm.Bus.X64.Products.Kit.Path
import ProverAsm.Bus.X64.Products.Kit.PathWant
import ProverAsm.Bus.X64.Products.Kit.PathHeap
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Bus.X64.Products.Begin.Entry
import all ProverAsm.Bus.X64.Products.Begin.Entry
import ProverAsm.Heavy

/-!
# A step of two levels: the room for the challenges (2665 to 2689 or 2773)
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.Products.Begin (add64 mul64 ofNat_word ult64)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

theorem room_ok : walkOk productsCode jumpTargets roomCuts atRoom wRoom = true ∧ walkOk productsCode jumpTargets roomCuts atGiven wGiven = true ∧ walkOk productsCode jumpTargets runCuts atNoRoom wNull = true := by decide +kernel

/-- The ranges that this code writes. -/
def roomL : List (Nat × Nat) := [(1192, 1200), (2184, 2208)]

theorem room_stay : stays roomL wRoom = true ∧ stays roomL wGiven = true ∧ stays [(0, 3072)] wNull = true ∧ ((wRoom ++ wGiven).all fun w ↦ w.wrR.isEmpty) = true := by decide +kernel

theorem room_called : (calls.any fun c ↦ c == (2674 - 1, some "malloc@GOTPCREL")) = true := by decide +kernel

/-- A word of the frame as a `usize`. -/
theorem usize_fw {m0 m : MachineData} {o i v : Nat} (h : FW m0 m (o + i) v) : UsizeAt m.dmem (off (gf m0 o) i) v := by
  have h2 := h.2 ▸ wordOf_lt_pow _ _ 8
  unfold FW at h
  rw [gf_add] at h
  exact ProverAsm.Bus.X64.usizeAt_of_wordAt h h2

theorem many_eval [Kraken.Labels] {env : Env} {r : Nat} (hr : r ≤ 56) (h : env.vars 21 = BitVec.ofNat 64 r) : manyC.eval env = false := by
  show (!CmpOp.ult.apply .W64 (env.vars 21) (BitVec.ofNat 64 384307168202282325) && !CmpOp.eq.apply .W64 (env.vars 21) (BitVec.ofNat 64 384307168202282325)) = false
  rw [h, ult64, ofNat_word (by omega), ofNat_word (by decide), decide_eq_true (by omega)]
  rfl

theorem size_eval [Kraken.Labels] {env : Env} {r : Nat} (h : env.vars 21 = BitVec.ofNat 64 r) : sizeS.eval env = BitVec.ofNat 64 (24 * r) := by
  show BinOp.add.apply .W64 (BinOp.mul.apply .W64 (env.vars 21) (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 (env.vars 21) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
  rw [h, mul64, mul64, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, add64, ← BitVec.ofNat_add]
  exact congrArg _ (by omega)

theorem deep_eval [Kraken.Labels] {env : Env} {n D : Nat} (hn : n ≤ 56) (hD : D ≤ 56) (h : env.vars 22 = BitVec.ofNat 64 D) (h' : env.vars 20 = BitVec.ofNat 64 n) : deepC.eval env = !decide (n = D) := by
  show (!CmpOp.eq.apply .W64 (env.vars 22) (env.vars 20)) = _
  rw [h, h', eq_dec, Bool.not_inj_iff, decide_eq_decide, ← BitVec.toNat_inj, ofNat_word (by omega), ofNat_word (by omega)]
  exact eq_comm

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {R : MachineState → Prop} {own l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {L : List (Nat × Nat)} {B : Bufs}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

/-- **The room for the challenges** of the `r` rounds. -/
theorem room (H : Home') (hp : Placed productsCode k) (hmal : MallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) {n r : Nat} (hn : n ≤ 56) (hD : g.D ≤ 56) (hr : r ≤ 56)
    (P : Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (hL : within roomL L = true) (h14 : reg st.data .r14 = BitVec.ofNat 64 n) (h2288 : FW m0 st.data 2288 r) (h2608 : FW m0 st.data 2608 384307168202282325)
    (h120 : FW m0 st.data 120 g.D) (hpc : st.pc = Host.addrOf (k + 2665)) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' (V : Buf), st'.pc = Host.addrOf (k + if n = g.D then 2689 else 2773) → Path' L hold h0 lines (depth m0) l1 (V.block 24 ++ l2) σ'' pv sp bytes st'.data → OwnSame (l1 ++ l2) st.data.dmem st'.data.dmem →
      FrSame m0 roomL st.data.dmem st'.data.dmem → V.At st'.data.dmem (gf m0 2184) 0 → r ≤ V.cap → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hsy : "malloc" ∈ runtimeSyms := by decide +kernel
  have hwr := List.all_eq_true.mp room_stay.2.2.2
  have P0 : Path' roomL (l1 ++ l2) st.data lines (depth m0) l1 l2 σ' pv sp bytes st.data := Path.start P.kept P.tr fun _ h ↦ h
  let vs : List (BitVec 64) := [gotAddr "malloc", 0, BitVec.ofNat 64 n, BitVec.ofNat 64 r, BitVec.ofNat 64 g.D]
  have hrs : atRoom.regions (ghosts m0 vs) = frameReg m0 :: [(gotAddr "malloc", 8)] := rfl
  have bg : (atRoom.envAt k (ghosts m0 vs) st.data).base 1 = gotAddr "malloc" := base_at (i := 0) hrs rfl
  have pc : ∀ {A : Cut2} {gs : Nat → BitVec 64} {m : MachineData} {st' : MachineState} {b : Bool}, gs 22 = BitVec.ofNat 64 g.D → gs 20 = BitVec.ofNat 64 n → deepC.eval (A.envAt k gs m) = b → st'.pc = Host.addrOf (k + if b then 2773 else 2689) →
      st'.pc = Host.addrOf (k + if n = g.D then 2689 else 2773) := fun {A gs m st' b} h1 h2 h3 h4 ↦ by
    rw [deep_eval hn hD h1 h2] at h3
    rw [h4, ← h3]
    by_cases h : n = g.D
    · rw [decide_eq_true h, ite_eq_left h]; rfl
    · rw [decide_eq_false h, ite_eq_right h]; rfl
  have mk : ∀ {m : MachineData} {V : Buf}, FW m0 m 2184 V.cap → FW m0 m 2192 V.ptr.toNat → FW m0 m 2200 0 → V.cap < 2 ^ 63 → V.ptr ≠ 0 → V.ptr.toNat % 8 = 0 → V.At m.dmem (gf m0 2184) 0 := fun {m V} h1 h2 h3 h4 h5 h6 ↦
    ⟨by have := usize_fw (o := 2184) (i := 0) h1; rwa [off, BitVec.add_zero] at this, usize_fw h2, usize_fw h3, Nat.zero_le _, h4, h5, h6⟩
  have zs := size_eval (env := atRoom.envAt k (ghosts m0 vs) st.data) (r := r) rfl
  have none : ∀ (b : Bool) (st1 : MachineState), Got rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ' lines (l1 ++ pv.block 1 ++ l2) atRoom (ghosts m0 vs) k st.data (roomW [(zeroC sizeS, true)] b (.lit 0) (.lit 8)) st1 →
      Path' roomL (l1 ++ l2) st.data lines (depth m0) l1 l2 σ' pv sp bytes st1.data → Reaches s0 st1 → Eventually (step1 Host.exe) R st1 := fun b st1 G P1 hs1 ↦ by
    obtain ⟨-, f1, -, -, w1, -⟩ := G.live rfl
    have h1 := of_decide_eq_true ((zero_eval (x := sizeS)).symm.trans G.conds.2.1)
    have h2 := congrArg BitVec.toNat (zs.symm.trans h1)
    rw [ofNat_word (by omega)] at h2
    have h3 : 24 * r = 0 := h2
    exact cont st1 σ' ⟨8, 0⟩ (pc rfl rfl G.conds.1 (G.stop _ rfl)) (Path.join P P1 P.sub hL) P1.own P1.frame (mk w1.1 w1.2.1 w1.2.2.1 (by decide) (by decide) (by decide)) (by show r ≤ 0; omega) hs1
  refine P0.want H (psIn g m0) hp (c := (0, 0)) room_ok.1 room_stay.1 hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H P.kept hsy) (List.pairwise_singleton _ _) hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_)
    (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact bg) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl (List.all_eq_true.mpr fun w hw ↦ hwr w (List.mem_append_left _ hw)))
    (fun w hw p hp' ↦ by rw [List.isEmpty_iff.mp (hwr w (List.mem_append_left _ hw))] at hp'; cases hp') hs
    ⟨fun st1 G1 _ _ ↦ ?_, fun st1 G1 hs1 hlv ↦ none true st1 G1 (hlv rfl).1 hs1, fun st1 G1 hs1 hlv ↦ none false st1 G1 (hlv rfl).1 hs1, fun st1 G1 hs1 hlv ↦ ?_, trivial⟩
  · simp only [atRoom, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    exacts [(P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, h14]
  · simp only [atRoom, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl
    · rw [bg, BitVec.add_zero]; exact got_label P.kept hsy
    exacts [frame_in H hrs (.ofNat h2288), frame_in H hrs (.ofNat h2608), frame_in H hrs (.ofNat h120)]
  · exact absurd ((many_eval hr rfl).symm.trans G1.conds.1) (by decide)
  obtain ⟨P1, -⟩ := hlv rfl
  obtain ⟨-, f1, -, r1, -, -⟩ := G1.live rfl
  have hr0 : 0 < r := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    have h1 := of_decide_eq_false ((zero_eval (x := sizeS)).symm.trans G1.conds.1)
    exact h1 (by rw [zs, h]; rfl)
  have hst := G1.stop _ rfl
  refine Path.malloc H (psIn g m0) hmal hSr hop P1 hst.1 (n := 24 * r) (by rw [r1.1, zs, ofNat_word (by omega)]) (by omega) hs1 fun st2 σ2 l2' hc P2 ha ↦ ?_
  rcases hc with ⟨hx, rfl⟩ | ⟨hx, hal, rfl⟩
  · exact refused (c := st1) H hp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ room_ok.2.2 room_stay.2.2.1 rfl rfl rfl rfl rfl (.head _) P2 (ha.pc.trans hst.2) hx ha.answered (by decide) hst.2 room_called rfl stop
  let V : Buf := ⟨reg st2.data .rax, r⟩
  have vb : V.block 24 = [(V.ptr, 24 * r)] := by rw [Buf.block, ite_eq_right (show r ≠ 0 by omega)]
  let vs2 : List (BitVec 64) := [0, 0, BitVec.ofNat 64 n, BitVec.ofNat 64 r, BitVec.ofNat 64 g.D, V.ptr]
  have hrs2 : atGiven.regions (ghosts m0 vs2) = frameReg m0 :: [] := rfl
  have some : ∀ (b : Bool) (st3 : MachineState), Got rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ2 lines (l1 ++ pv.block 1 ++ ((reg st2.data .rax, 24 * r) :: l2)) atGiven (ghosts m0 vs2) k st2.data (roomW [] b (.var 21) (.var 23)) st3 →
      Path' roomL (l1 ++ l2) st.data lines (depth m0) l1 ((reg st2.data .rax, 24 * r) :: l2) σ2 pv sp bytes st3.data → Reaches s0 st3 → Eventually (step1 Host.exe) R st3 := fun b st3 G P3 hs3 ↦ by
    obtain ⟨-, f3, -, -, w3, -⟩ := G.live rfl
    exact cont st3 σ2 V (pc rfl rfl G.conds.1 (G.stop _ rfl)) (by rw [vb]; exact Path.join P P3 P.sub hL) P3.own P3.frame (mk (word_nat (show r < 2 ^ 64 by omega) w3.1) w3.2.1 w3.2.2.1 (show r < _ by omega) hx (hal 3 (by decide) (by omega))) le_rfl hs3
  refine P2.want H (psIn g m0) hp (c := (0, 0)) room_ok.2.1 room_stay.2.1 hrs2 (fun _ h ↦ by cases h) .nil (ha.pc.trans hst.2) (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (.inl (List.all_eq_true.mpr fun w hw ↦ hwr w (List.mem_append_right _ hw))) (fun w hw p hp' ↦ by rw [List.isEmpty_iff.mp (hwr w (List.mem_append_right _ hw))] at hp'; cases hp') ha.reach
    ⟨fun st3 G3 _ _ ↦ ?_, fun st3 G3 hs3 hlv ↦ some true st3 G3 (hlv rfl).1 hs3, fun st3 G3 hs3 hlv ↦ some false st3 G3 (hlv rfl).1 hs3, trivial⟩
  · simp only [atGiven, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    exacts [(P2.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs2 0).symm, (ha.regs .r14 rfl).trans r1.2.1, rfl]
  · simp only [atGiven, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    exacts [frame_in H hrs2 (.ofNat (ha.frame.word rfl (by decide) (f1.word rfl (by decide) h2288))), frame_in H hrs2 (.ofNat (ha.frame.word rfl (by decide) (f1.word rfl (by decide) h120)))]
  · exact absurd (of_decide_eq_true ((zero_eval (x := .var 23)).symm.trans G3.conds.1)) hx

end

#guard_axioms room

end ProverAsm.Bus.X64.Products.Two
