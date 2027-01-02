module

public import ProverAsm.Bus.X64.Balance.Trees.Found
import all ProverAsm.Bus.X64.Balance.Trees.T1Cuts
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Heavy

/-!
# A block in the scan for a side's first range (x86-64)

At 3186 the code looks at block `j` (`none_step`): it gives the side no range, or the code asks for the ranges' buffer. `AtFst` is the return of that `malloc` (3208).
-/

namespace ProverAsm.Bus.X64.Balance.Trees

open LeanVM.Parameters LeanVM.Prover
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Bus.X64.Balance.Serial ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Model.Bus.Leaves (LeafBlock)
open ProverAsm.Model.Bus.Stages (BusState)
open LeanVM.Protocol.Compile (Sponge)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

/-- **The buffer of side `l`'s ranges is there**: block `j` gives the first range. -/
structure AtFst [Host] (k : Nat) (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (O : Nat → BitVec 64 × Nat) (l j : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  tr : ∃ σ', Tr c F B V G ts s sp O l (vb 16 (p, 4)) σ' lines st.data
  pc : st.pc = Host.addrOf (k + 3208)
  more : j < (lbsOf c.a s).length
  none : acc c.a s l j = []
  one : isOne l (lbsOf c.a s)[j] = true
  ptr : PtrOk p
  rax : reg st.data .rax = p
  r13 : reg st.data .r13 = N (lbsOf c.a s)[j].kappa
  rbx : reg st.data .rbx = N (lbsOf c.a s)[j].offset
  r15 : reg st.data .r15 = N (lbsOf c.a s)[j].rows
  r14 : reg st.data .r14 = off B.buf.1 (88 * (j + 1))
  rbp : reg st.data .rbp = N l
  r12 : reg st.data .r12 = N (3 * l)
  sav : AllOf (fun p : Nat × Nat ↦ FW c st.data p.1 p.2) (savW c V s l)

/-! ## The code's tests of a block -/

def cLast : SBool := .cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551528) (va 0)) (.lit 0)
/-- The side is another. -/
def cSd (i l : Nat) : SBool := .not (.cmp .eq .W64 (va i) (.lit l))
/-- The block is small. -/
def cSm (i : Nat) : SBool := .cmp .ult .W64 (va i) (.lit 4)
def shS (r i : Nat) : Sym := .bin .shr .W64 (va r) (.bin .and .W32 (va i) (.lit 63))
/-- No row is padding. -/
def cFl (r i : Nat) : SBool := .not (.cmp .eq .W64 (.bin .and .W64 (shS r i) (shS r i)) (.lit 0))

def endR : List (Reg64 × Sym) := [(.r8, va 1), (.rdi, va 2), (.r9, va 3), (.rbx, va 4), (.r11, va 5), (.r12, .reg .r12), (.r10, .reg .r10), (.rsi, .reg .rsi), (.r13, va 14), (.r15, va 12), (.rcx, va 10), (.rax, va 13), (.rdx, va 11), (.r14, .lit 0), (.rbp, .lit 0)]
def nextR (l : Nat) : List (Reg64 × Sym) := [(.r8, va 1), (.rdi, va 2), (.r9, va 3), (.rbx, va 4), (.r11, va 5), (.r12, .reg .r12), (.r10, .reg .r10), (.rsi, .reg .rsi), (.rbp, .lit l), (.r14, .ptr 1 88), (.rax, .bin .add .W64 (.lit 18446744073709551528) (va 0))]

def W2 (l : Nat) : Prop := ∃ S0 S1 S2 S3 S4 S5 S6, run code jtT [3130, 3186] (q2 l).i (q2 l).S = some [⟨[(cLast, true), (cSd 6 l, true)], S0, .at 3130⟩, ⟨[(cLast, false), (cSd 6 l, true)], S1, .at 3186⟩,
    ⟨[(cLast, true), (cSm 8, true), (cSd 6 l, false)], S2, .at 3130⟩, ⟨[(cLast, false), (cSm 8, true), (cSd 6 l, false)], S3, .at 3186⟩,
    ⟨[(cLast, true), (cFl 9 8, true), (cSm 8, false), (cSd 6 l, false)], S4, .at 3130⟩, ⟨[(cLast, false), (cFl 9 8, true), (cSm 8, false), (cSd 6 l, false)], S5, .at 3186⟩,
    ⟨[(cFl 9 8, false), (cSm 8, false), (cSd 6 l, false)], S6, .call "malloc" 3208⟩] ∧
  (lfOk [88, 8] 1 (q2 l) 8 [] endR [] S0 && lfOk [88, 8] 1 (q2 l) 8 [] endR [] S2 && lfOk [88, 8] 1 (q2 l) 8 [] endR [] S4) = true ∧
  (lfOk [88, 8] 1 (q2 l) 8 [] (nextR l) [] S1 && lfOk [88, 8] 1 (q2 l) 8 [] (nextR l) [] S3 && lfOk [88, 8] 1 (q2 l) 8 [] (nextR l) [] S5) = true ∧
  lfOk [88, 8] 1 (q2 l) 0 [(0, 0, 8), (0, 144, 152), (0, 192, 200), (0, 104, 112), (0, 120, 128), (0, 56, 64)] [(.rdi, .lit 64), (.r13, .bin .and .W32 (va 8) (.lit 63)), (.rbx, va 7), (.r15, va 9), (.r14, .ptr 1 88), (.rbp, .lit l), (.r12, .reg .r12)]
    [(136, va 2), (184, va 4), (96, va 1), (112, va 3), (48, va 5)] S6 = true

end

public section

theorem w2_ok : ∀ l < 3, W2 l
  | 0, _ => ⟨_, _, _, _, _, _, _, y2_0, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 1, _ => ⟨_, _, _, _, _, _, _, y2_1, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 2, _ => ⟨_, _, _, _, _, _, _, y2_2, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem side_dec {x l : Nat} {b : Bool} (hx : x < 2 ^ 64) (hl : l < 2 ^ 64) (h : (!CmpOp.eq.apply .W64 (N x) (BitVec.ofNat 64 l)) = b) : b = decide (x ≠ l) := by
  have h1 := eq_dec (b := !b) (by rw [← h, Bool.not_not])
  rw [← Bool.not_not (b := b), h1, ← decide_not]
  exact decide_eq_decide.mpr (not_congr (N_inj hx hl))

theorem small_dec {x : Nat} {b : Bool} (hx : x < 2 ^ 64) (h : CmpOp.ult.apply .W64 (N x) (BitVec.ofNat 64 4) = b) : b = decide (x < 4) := by
  rw [ult_dec h, ofNat_nat hx]
  rfl

theorem last_dec {n j : Nat} {b : Bool} (hj : j < n) (hn : n < 2 ^ 57) (h : CmpOp.eq.apply .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551528) (N (88 * (n - j)))) (BitVec.ofNat 64 0) = b) : b = decide (j + 1 = n) := by
  rw [sub_88 hj] at h
  rw [eq_dec h]
  exact decide_eq_decide.mpr ((N_inj (by omega) (by omega)).trans (by omega))

section
variable [Host] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {O : Nat → BitVec 64 × Nat} {s0 st : MachineState} {k l j : Nat} {X : List (BitVec 64 × Nat)}

/-- The number of `LeafBlock`s, and where the first is. -/
theorem Tr.num (h : Tr c F B V G ts s sp O l X σ' lines st.data) : (lbsOf c.a s).length < 2 ^ 57 ∧ (∀ j < (lbsOf c.a s).length, OwnPart (ownT c F B V G ts s O l ++ X) (off B.buf.1 (88 * j), 88)) := by
  obtain ⟨hnb, hm, hbw, -⟩ := h.buf
  refine ⟨?_, fun j hj ↦ ⟨_, List.mem_append_left _ (hm (by omega)), 88 * j, rfl, show 88 * j + 88 ≤ 88 * B.buf.2 by omega, show 0 < 88 by decide⟩⟩
  by_cases h0 : 0 < (lbsOf c.a s).length
  · have := (own_live h.body.call (List.mem_append_left X (hm h0))).2.2.2.1
    simp only at this
    omega
  · omega

omit [Host] in
theorem ownT_perm {y : BitVec 64 × Nat} {W : List (BitVec 64 × Nat)} : (y :: (W ++ [])).Perm (W ++ [y]) := by
  rw [List.append_nil]
  exact (List.perm_append_singleton y W).symm

/-- **A block of the scan for the first range.** -/
theorem none_step {Sr : Nat} (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (hSr : Sr + 2464 ≤ c.S) (hj' : ∃ calls, leafJobAllocs calls) (hmal : MallocSpec c.rt Sr) (h : AtNone k c F B V G ts s sp lines O l j st) (hl : l < 3) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ BalanceRefused k s0 st' ∨ (AtNone k c F B V G ts s sp lines O l (j + 1) st' ∨ AtEnd k c F B V G ts s sp lines O l (8, 0) st' ∨ ∃ p, AtFst k c F B V G ts s sp lines O l j p st') ∧ Reaches s0 st') st := by
  obtain ⟨⟨σ', h⟩, hpc, hj, h0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, -⟩, ⟨w0, w1, w2, w3, w4, w5, -⟩, r9, r10, r11⟩ := h
  have b := h.body
  obtain ⟨S0, S1, S2, S3, S4, S5, S6, hw, n1, n2, n3⟩ := w2_ok l hl
  simp only [Bool.and_eq_true] at n1 n2
  obtain ⟨hn, hown⟩ := h.num
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := h.block hE hj
  obtain ⟨c1, d1⟩ := h.cap_lt (k := 0) (by decide) hl
  obtain ⟨c2, d2⟩ := h.cap_lt (k := 1) (by decide) hl
  obtain ⟨c3, d3⟩ := h.cap_lt (k := 2) (by decide) hl
  have hk4 : 2 ^ (lbsOf c.a s)[j].kappa < 2 ^ 60 := by omega
  let x := (lbsOf c.a s)[j]
  let vs : List (BitVec 64) := [N (88 * ((lbsOf c.a s).length - j)), N (capT c s 0 l), V 0 l, N (capT c s 1 l), V 1 l, N (capT c s 2 l), N x.side, N x.offset, N x.kappa, N x.rows, V 2 l, N (l + 1), N (sizT c s 1 l), N (sizT c s 2 l), N (sizT c s 0 l)]
  let rw' : List (BitVec 64 × Nat) := [(off B.buf.1 (88 * j), 88)]
  let rr : List (BitVec 64 × Nat) := [(gotAddr "malloc", 8)]
  let E := (q2 l).envAt k (gh c.m0 (rw' ++ rr) vs) st.data
  have hlast : (lbsOf c.a s).length = j + 1 → isOne l x = false → onesM c.a s l = [] := fun e1 e2 ↦ by rw [ones_eq, e1, acc_skip hj e2, h0]; exact List.mergeSort_nil
  have kEnd : ∀ {cs S}, lfOk [88, 8] 1 (q2 l) 8 [] endR [] S = true → isOne l x = false → j + 1 = (lbsOf c.a s).length → ∀ st1, (⟨cs, S, .at 3130⟩ : Leaf).Holds E k st1 → Reaches st st1 →
      (∀ {o δ' : Nat} (lim : List (Nat × Nat × Nat)), S.reg .rsp = some (.ptr 0 (o : Int)) → o + δ' = 8 → writesWithin S lim = true → limOk [88, 8] 1 lim = true → Kp c σ' lines (ownT c F B V G ts s O l ++ []) rw' lim δ' st.data st1.data) →
      AtEnd k c F B V G ts s sp lines O l (8, 0) st1 := fun hk hx e st1 hl1 _ hk1 ↦ by
    obtain ⟨K, ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, -⟩, -⟩ := lf_out (rw := rw') (rr := rr) (vs := vs) hl1 hk1 hk
    have hst : Stay c [] (psRegion c :: (ownT c F B V G ts s O l ++ [])) st.data st1.data := K.stay0 hE b (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
    have e0 := hlast e.symm hx
    exact ⟨⟨σ', h.keep hE (by omega) K.body ⟨hst.fr.mono rfl, hst.own⟩⟩, hl1.2.2, by rw [e0]; exact Nat.zero_le _, Nat.two_pow_pos _, by unfold PtrOk; decide, by rw [e0]; exact ⟨show (8 : BitVec 64).toNat + 16 * 0 ≤ 2 ^ 64 by decide, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩,
      ⟨g1, g2, g3, g4, g5, g6.trans r6, g7.trans r7, g8.trans r8, g9, g10, g11, g12, g13, g14, trivial⟩, by rw [e0]; exact g15, hst.fw w0 rfl (by omega)⟩
  have kNext : ∀ {cs S}, lfOk [88, 8] 1 (q2 l) 8 [] (nextR l) [] S = true → isOne l x = false → j + 1 ≠ (lbsOf c.a s).length → ∀ st1, (⟨cs, S, .at 3186⟩ : Leaf).Holds E k st1 → Reaches st st1 →
      (∀ {o δ' : Nat} (lim : List (Nat × Nat × Nat)), S.reg .rsp = some (.ptr 0 (o : Int)) → o + δ' = 8 → writesWithin S lim = true → limOk [88, 8] 1 lim = true → Kp c σ' lines (ownT c F B V G ts s O l ++ []) rw' lim δ' st.data st1.data) →
      AtNone k c F B V G ts s sp lines O l (j + 1) st1 := fun hk hx e st1 hl1 _ hk1 ↦ by
    obtain ⟨K, ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, -⟩, -⟩ := lf_out (rw := rw') (rr := rr) (vs := vs) hl1 hk1 hk
    have hst : Stay c [] (psRegion c :: (ownT c F B V G ts s O l ++ [])) st.data st1.data := K.stay0 hE b (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
    have fw : ∀ {o v}, FW c st.data o v → o + 8 ≤ 2528 → FW c st1.data o v := fun h ho ↦ hst.fw h rfl ho
    exact ⟨⟨σ', h.keep hE (by omega) K.body ⟨hst.fr.mono rfl, hst.own⟩⟩, hl1.2.2, by omega, by rw [acc_skip hj hx, h0], ⟨g1, g2, g3, g4, g5, g6.trans r6, g7.trans r7, g8.trans r8, trivial⟩,
      ⟨fw w0 (by omega), fw w1 (by omega), fw w2 (by omega), fw w3 (by omega), fw w4 (by omega), fw w5 (by omega), trivial⟩, g9, g10.trans (off_off _ _ 88), g11.trans (sub_88 hj)⟩
  have tl : ∀ {b}, cLast.eval E = b → b = decide (j + 1 = (lbsOf c.a s).length) := fun h ↦ last_dec hj hn h
  have ts' : ∀ {b}, (cSd 6 l).eval E = b → b = decide (x.side ≠ l) := fun h ↦ side_dec (show x.side < 2 ^ 64 by have : x.side < 3 := f5; omega) (by omega) h
  have tm' : ∀ {b}, (cSm 8).eval E = b → b = decide (x.kappa < 4) := fun h ↦ small_dec (show x.kappa < 2 ^ 64 by have : x.kappa < 60 := f7; omega) h
  have tf : ∀ {b}, (cFl 9 8).eval E = b → b = decide (2 ^ x.kappa ≤ x.rows) := fun h ↦ full_dec f8 f7 h
  refine tm_walkG hE b hS hp rw' rr vs hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact hown j hj) (List.pairwise_singleton _ _) (fun r hr ↦ .inr ⟨"malloc", by decide +kernel, List.mem_singleton.mp hr⟩) (fun p hp' ↦ ?_)
    (fun x hx ↦ ?_) (fun p hp' ↦ by obtain rfl := List.mem_singleton.mp hp'; rfl) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st1 hl1 hr1 hk1 ↦ .done _ (.inr ⟨.inr (.inl (kEnd n1.1.1 (isOne_side (of_decide_eq_true (ts' hl1.2.1.2.1).symm)) (of_decide_eq_true (tl hl1.2.1.1).symm) st1 hl1 hr1 hk1)), hr.trans hr1⟩),
      fun st1 hl1 hr1 hk1 ↦ .done _ (.inr ⟨.inl (kNext n2.1.1 (isOne_side (of_decide_eq_true (ts' hl1.2.1.2.1).symm)) (of_decide_eq_false (tl hl1.2.1.1).symm) st1 hl1 hr1 hk1), hr.trans hr1⟩),
      fun st1 hl1 hr1 hk1 ↦ .done _ (.inr ⟨.inr (.inl (kEnd n1.1.2 (isOne_small (of_decide_eq_true (tm' hl1.2.1.2.1).symm)) (of_decide_eq_true (tl hl1.2.1.1).symm) st1 hl1 hr1 hk1)), hr.trans hr1⟩),
      fun st1 hl1 hr1 hk1 ↦ .done _ (.inr ⟨.inl (kNext n2.1.2 (isOne_small (of_decide_eq_true (tm' hl1.2.1.2.1).symm)) (of_decide_eq_false (tl hl1.2.1.1).symm) st1 hl1 hr1 hk1), hr.trans hr1⟩),
      fun st1 hl1 hr1 hk1 ↦ .done _ (.inr ⟨.inr (.inl (kEnd n1.2 (isOne_full (of_decide_eq_true (tf hl1.2.1.2.1).symm)) (of_decide_eq_true (tl hl1.2.1.1).symm) st1 hl1 hr1 hk1)), hr.trans hr1⟩),
      fun st1 hl1 hr1 hk1 ↦ .done _ (.inr ⟨.inl (kNext n2.2 (isOne_full (of_decide_eq_true (tf hl1.2.1.2.1).symm)) (of_decide_eq_false (tl hl1.2.1.1).symm) st1 hl1 hr1 hk1), hr.trans hr1⟩),
      fun st1 hl1 hr1 hk1 ↦ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact r10.trans (BitVec.add_zero _).symm
    · exact r11
    · exact r9
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, (ofNat_nat (show x.side < 2 ^ 64 by have : x.side < 3 := f5; omega)).symm ▸ f1⟩
    · exact ⟨rfl, (ofNat_nat (show x.offset < 2 ^ 64 from Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_trans f6 (by decide)))).symm ▸ f2⟩
    · exact ⟨rfl, (ofNat_nat (show x.kappa < 2 ^ 64 by have : x.kappa < 60 := f7; omega)).symm ▸ f3⟩
    · exact ⟨rfl, (ofNat_nat f8).symm ▸ f4⟩
    · exact ⟨rfl, fw_in w1 rfl⟩
    · exact ⟨rfl, fw_in w2 (ofNat_nat (by omega))⟩
    · exact ⟨rfl, fw_in w3 (ofNat_nat (by omega))⟩
    · exact ⟨rfl, fw_in w4 (ofNat_nat (by omega))⟩
    · exact ⟨rfl, fw_in w5 (ofNat_nat (by omega))⟩
    · exact ⟨rfl, (BitVec.add_zero (gotAddr "malloc")).symm ▸ Body.got b (by decide +kernel)⟩
  · obtain ⟨K, ⟨g1, g2, g3, g4, g5, g6, g7, -⟩, ⟨u1, u2, u3, u4, u5, -⟩⟩ := lf_out (rw := rw') (rr := rr) (vs := vs) hl1 hk1 n3
    have hst : Stay c scanL (psRegion c :: (ownT c F B V G ts s O l ++ [])) st.data st1.data := K.stay0 hE b (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
    have hst' : Stay c [(0, 0), (136, 144), (184, 192), (96, 104), (112, 120), (48, 56)] (psRegion c :: (ownT c F B V G ts s O l ++ [])) st.data st1.data := K.stay0 hE b (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
    have hone : isOne l x = true := isOne_yes (by simpa using (ts' hl1.2.1.2.2.1).symm) (by simpa using (tm' hl1.2.1.2.1).symm) (by simpa using (tf hl1.2.1.1).symm)
    refine Body.malloc (b := K.body) hj' hmal hE hSr hl1.2.2.1 (n := 64) (by rw [g1]; rfl) (by decide) hl1.2.2.2 (by decide +kernel) (hr.trans hr1) fun σ2 st2 hpc2 hsv hs2 hr2 hx ↦ ?_
    have hs2' : Stay c [] (psRegion c :: (ownT c F B V G ts s O l ++ [])) st1.data st2.data := hs2
    rcases hx with ⟨h2, b2, href⟩ | ⟨h2, hal, -, b2⟩
    · -- the allocation was refused
      refine tm_walk hE b2 hS hp [] [] [] y3n hpc2 rfl rfl (Nat.zero_le _) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp' ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
        (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨rfl, trivial⟩ ⟨fun st3 hl3 hr3 _ ↦ .done _ (.inl (href st3 hr3 (.inl ⟨hl3.2.2.1, ?_⟩))), trivial⟩
      · obtain rfl := List.mem_singleton.mp hp'
        exact h2
      · exact fun e ↦ absurd ((hl3.1.regs .rdi (.lit 8) (by decide +kernel)).symm.trans e) (show ¬ BitVec.ofNat 64 8 = 0 by decide)
    · have hk63 : BinOp.apply .and .W32 (N x.kappa) (BitVec.ofNat 64 63) = N x.kappa := and63 _ f7
      have fw : ∀ {o v}, FW c st1.data o v → o + 8 ≤ 2528 → FW c st2.data o v := fun h ho ↦ hs2'.fw h rfl ho
      have hsT : Stay c scanL (psRegion c :: ownT c F B V G ts s O l) st.data st2.data :=
        ⟨(hst.fr.trans hs2'.fr).mono rfl, (hst.own.trans hs2'.own).sub fun _ hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hb)⟩
      have b2' : Body c σ2 lines (ownT c F B V G ts s O l ++ vb 16 (reg st2.data .rax, 4)) 0 st2.data := b2.perm ownT_perm.symm
      refine .done _ (.inr ⟨.inr (.inr ⟨reg st2.data .rax, ⟨⟨σ2, h.step hE (by omega) b2' hsT⟩, hpc2, hj, h0, hone, ⟨h2, ?_⟩, rfl, (hsv _ rfl).trans (g2.trans hk63), (hsv _ rfl).trans g3, (hsv _ rfl).trans g4,
        (hsv _ rfl).trans (g5.trans (off_off _ _ 88)), (hsv _ rfl).trans g6, (hsv _ rfl).trans (g7.trans r6), ?_⟩⟩), hr2⟩)
      · exact Nat.mod_eq_zero_of_dvd ((show 8 ∣ 2 ^ 3 from ⟨1, rfl⟩).trans (Nat.dvd_of_mod_eq_zero (hal 3 (by decide) (by decide))))
      · refine ⟨fw u1 (by omega), fw u2 (by omega), fw ((ofNat_nat (show capT c s 0 l < 2 ^ 64 by omega)) ▸ u3) (by omega), fw ((ofNat_nat (show capT c s 1 l < 2 ^ 64 by omega)) ▸ u4) (by omega), fw ((ofNat_nat (show capT c s 2 l < 2 ^ 64 by omega)) ▸ u5) (by omega), ?_⟩
        exact ⟨fw (hst'.fw w1 rfl (by omega)) (by omega), fw (hst'.fw w2 rfl (by omega)) (by omega), fw (hst'.fw w3 rfl (by omega)) (by omega), fw (hst'.fw w4 rfl (by omega)) (by omega), fw (hst'.fw w5 rfl (by omega)) (by omega), trivial⟩

end

#guard_axioms none_step

end

end ProverAsm.Bus.X64.Balance.Trees
