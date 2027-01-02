module

public import ProverAsm.Bus.X64.Balance.Trees.Scan
import all ProverAsm.Bus.X64.Balance.Trees.T1Cuts
import ProverAsm.Heavy

/-!
# A side's first range (x86-64)

From the return of `malloc` (3208) the code writes the range, and comes to the scan for more (3231), or to the side's end (3130) if the block is the last (`first_step`).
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

def cNil : SBool := .cmp .eq .W64 (.bin .and .W64 (.ptr 1 0) (.ptr 1 0)) (.lit 0)
def cStop : SBool := .cmp .eq .W64 (va 3) (va 4)

/-- A range's start and end. -/
def sFrom (o r : Nat) : Sym := .bin .add .W64 (va o) (va r)
def sTo (o i : Nat) : Sym := .bin .add .W64 (va o) (.bin .shl .W64 (.lit 1) (va i))

def W3 : Prop := ∃ S0 S1 S2, run code jtT [3130, 3231, 4672] q3.i q3.S = some [⟨[(cNil, true)], S0, .at 4672⟩, ⟨[(cStop, true), (cNil, false)], S1, .at 3130⟩, ⟨[(cStop, false), (cNil, false)], S2, .at 3231⟩] ∧
  (lfOk [64] 1 q3 8 [(1, 0, 16), (0, 24, 32), (0, 2088, 2112)] [(.r8, va 8), (.rdi, va 6), (.r9, va 9), (.rbx, va 7), (.r11, va 10), (.r12, .reg .r12), (.r10, .ptr 0 296), (.rsi, va 5), (.r13, va 15), (.r15, va 13), (.rcx, va 11), (.rax, va 14), (.rdx, va 12), (.r14, .lit 4),
    (.rbp, .lit 1)] [(16, .ptr 1 0)] S1 && hasWord q3 S1 1 0 (sFrom 1 2) && hasWord q3 S1 1 8 (sTo 1 0)) = true ∧
  (lfOk [64] 1 q3 8 [(1, 0, 16), (0, 24, 32), (0, 2088, 2112), (0, 152, 160)] [(.rbp, .reg .rbp), (.r12, .reg .r12), (.r14, va 3), (.rdx, va 4)] [(16, .ptr 1 0), (2080, .lit 4), (2088, .ptr 1 0), (144, .lit 1)] S2 && hasWord q3 S2 1 0 (sFrom 1 2) &&
    hasWord q3 S2 1 8 (sTo 1 0)) = true

end

public section

theorem w3_ok : W3 := ⟨_, _, _, y3, by decide +kernel, by decide +kernel⟩

theorem and_self64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by simp [BinOp.apply, ext, low, Width.bits]

theorem add_zero0 (p : BitVec 64) : p + BitVec.ofInt 64 0 = p := BitVec.add_zero p

/-- A range's two values. -/
theorem range_vals {o r n : Nat} (hn : n < 60) : BinOp.apply .add .W64 (N o) (N r) = N (o + r) ∧ BinOp.apply .add .W64 (N o) (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (N n)) = N (o + 2 ^ n) :=
  ⟨add_N _ _, by rw [pow_shl n hn]; exact add_N _ _⟩

section
variable [Host] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {O : Nat → BitVec 64 × Nat} {s0 st : MachineState} {k l j : Nat} {W Y : List (BitVec 64 × Nat)}

/-- **A walk that writes in the blocks `Y` only** leaves the blocks `W` and the `ProverState`. -/
theorem Kp.stayT {lim : List (Nat × Nat × Nat)} {rw' : List (BitVec 64 × Nat)} {δ : Nat} {m m' : MachineData} (K : Kp c σ' lines (W ++ Y) rw' lim δ m m') (hE : AtEntry c) (b : Body c σ' lines (W ++ Y) 0 m)
    (hY : ∀ r ∈ rw', ∃ y ∈ Y, ∀ q, InRange r.1 r.2 q → InRange y.1 y.2 q) {L : List (Nat × Nat)} (hL : ((frOf lim).all fun r ↦ Nat.ble r.2 r.1 || L.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) : Stay c L (psRegion c :: W) m m' := by
  refine K.stay hE b (fun x hx ↦ (List.mem_cons.mp hx).imp_right (List.mem_append_left _)) (fun p hp h0 r hr x hx q hq hq' ↦ ?_) hL
  obtain ⟨y, hy, hin⟩ := hY r (List.mem_of_getElem? hr)
  have hy' : y ∈ W ++ Y := List.mem_append_right _ hy
  rcases List.mem_cons.mp hx with rfl | hx
  · exact b.call.own_ps hE.home hy' (hin q hq') hq
  · have e := own_eq b.call (List.mem_append_left Y hx) hy' hq (hin q hq')
    exact (List.nodup_append.mp (own_nodup b.call)).2.2 x hx y hy e

/-- A range's padding rows are numbers. -/
theorem rg_lt (hE : AtEntry c) {X : List (BitVec 64 × Nat)} (h : Tr c F B V G ts s sp O l X σ' lines st.data) (hj : j < (lbsOf c.a s).length) (ho : isOne l (lbsOf c.a s)[j] = true) :
    (rg (lbsOf c.a s)[j]).1 < 2 ^ 64 ∧ (rg (lbsOf c.a s)[j]).2 < 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, f6, -⟩ := h.block hE hj
  unfold isOne at ho
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
  have := ho.2.2
  unfold rg
  dsimp only
  omega

/-- **The first range.** -/
theorem first_step {p : BitVec 64} (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (h : AtFst k c F B V G ts s sp lines O l j p st) (hl : l < 3) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (AtSome k c F B V G ts s sp lines O l (j + 1) (p, 4) st' ∨ AtEnd k c F B V G ts s sp lines O l (p, 4) st') ∧ Reaches s0 st') st := by
  obtain ⟨⟨σ', h⟩, hpc, hj, h0, hone, hptr, r1, r2, r3, r4, r5, r6, r7, ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, -⟩⟩ := h
  have b := h.body
  obtain ⟨S0, S1, S2, hw, n1, n2⟩ := w3_ok
  simp only [Bool.and_eq_true] at n1 n2
  obtain ⟨⟨n1, n1a⟩, n1b⟩ := n1
  obtain ⟨⟨n2, n2a⟩, n2b⟩ := n2
  obtain ⟨hn, hown⟩ := h.num
  obtain ⟨hg1, hg2⟩ := rg_lt hE h hj hone
  obtain ⟨-, -, -, -, -, f6, f7, f8⟩ := h.block hE hj
  obtain ⟨c1, d1⟩ := h.cap_lt (k := 0) (by decide) hl
  obtain ⟨c2, d2⟩ := h.cap_lt (k := 1) (by decide) hl
  obtain ⟨c3, d3⟩ := h.cap_lt (k := 2) (by decide) hl
  have hY : (p, 64) ∈ ownT c F B V G ts s O l ++ vb 16 (p, 4) := List.mem_append_right _ (List.mem_singleton_self (p, 64))
  have hpw : p.toNat + 64 < 2 ^ 64 := (own_live b.call hY).2.2.2.2.2
  let x := (lbsOf c.a s)[j]
  let vs : List (BitVec 64) := [N x.kappa, N x.offset, N x.rows, off B.buf.1 (88 * (j + 1)), off B.buf.1 (88 * (lbsOf c.a s).length), N (88 * (lbsOf c.a s).length), V 0 l, V 1 l, N (capT c s 0 l), N (capT c s 1 l), N (capT c s 2 l), V 2 l, N (l + 1),
    N (sizT c s 1 l), N (sizT c s 2 l), N (sizT c s 0 l)]
  let rw' : List (BitVec 64 × Nat) := [(p, 64)]
  have hacc : acc c.a s l (j + 1) = [rg x] := by rw [acc_push hj hone, h0]; rfl
  obtain ⟨v1, v2⟩ := range_vals (o := x.offset) (r := x.rows) f7
  have hrg : ∀ {d : DataMem}, WordAt d (off p 0) 8 (BinOp.apply .add .W64 (N x.offset) (N x.rows)).toNat → WordAt d (off p 8) 8 (BinOp.apply .add .W64 (N x.offset) (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (N x.kappa))).toNat → RangesAt d p [rg x] := fun h1 h2 ↦ by
    rw [v1, ofNat_nat (show x.offset + x.rows < 2 ^ 64 from hg1)] at h1
    rw [v2, ofNat_nat (show x.offset + 2 ^ x.kappa < 2 ^ 64 from hg2)] at h2
    exact ranges_push (d := st.data.dmem) (rs := []) (x := rg x) ⟨show p.toNat + 16 * 0 ≤ 2 ^ 64 by omega, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩ (fun i hi ↦ absurd hi (Nat.not_lt_zero _)) (show p.toNat + 16 * (0 + 1) ≤ 2 ^ 64 by omega)
      (ProverAsm.Bus.X64.usizeAt_of_wordAt h1 hg1) (ProverAsm.Bus.X64.usizeAt_of_wordAt h2 hg2)
  have hYs : ∀ r ∈ rw', ∃ y ∈ vb 16 (p, 4), ∀ q, InRange r.1 r.2 q → InRange y.1 y.2 q := fun r hr ↦ ⟨(p, 64), List.mem_singleton_self (p, 64), fun q hq ↦ List.mem_singleton.mp hr ▸ hq⟩
  have tst : ∀ {b}, CmpOp.eq.apply .W64 (off B.buf.1 (88 * (j + 1))) (off B.buf.1 (88 * (lbsOf c.a s).length)) = b → b = decide (j + 1 = (lbsOf c.a s).length) := fun h ↦ by
    rw [eq_dec h]
    exact decide_eq_decide.mpr ((offs_inj (by omega) (by omega)).trans (by omega))
  refine tm_walk hE b hS hp rw' [] vs hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact ⟨_, hY, 0, (BitVec.add_zero p).symm, Nat.le_refl _, show 0 < 64 by decide⟩) (List.pairwise_singleton _ _)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl1 _ _ ↦ ?_, fun st1 hl1 hr1 hk1 ↦ .done _ ⟨.inr ?_, hr.trans hr1⟩, fun st1 hl1 hr1 hk1 ↦ .done _ ⟨.inl ?_, hr.trans hr1⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact r1.trans (BitVec.add_zero _).symm
    · exact r2
    · exact r3
    · exact r4
    · exact r5
  · simp only [List.mem_cons, savedW, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, fw_in h.stop rfl⟩
    · exact ⟨rfl, fw_in h.bytes (ofNat_nat (by omega))⟩
    · exact ⟨rfl, fw_in w1 rfl⟩
    · exact ⟨rfl, fw_in w2 rfl⟩
    · exact ⟨rfl, fw_in w3 (ofNat_nat (by omega))⟩
    · exact ⟨rfl, fw_in w4 (ofNat_nat (by omega))⟩
    · exact ⟨rfl, fw_in w5 (ofNat_nat (by omega))⟩
    · exact ⟨rfl, fw_in w6 rfl⟩
    · exact ⟨rfl, fw_in w7 (ofNat_nat (by omega))⟩
    · exact ⟨rfl, fw_in w8 (ofNat_nat (by omega))⟩
    · exact ⟨rfl, fw_in w9 (ofNat_nat (by omega))⟩
    · exact ⟨rfl, fw_in w10 (ofNat_nat (by omega))⟩
  · have e := of_decide_eq_true (eq_dec (show CmpOp.eq.apply .W64 (BinOp.apply .and .W64 (p + BitVec.ofInt 64 0) (p + BitVec.ofInt 64 0)) (BitVec.ofNat 64 0) = true from hl1.2.1.1)).symm
    rw [and_self64, add_zero0] at e
    exact (hptr.1 e).elim
  · obtain ⟨K, ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, -⟩, ⟨u1, -⟩⟩ := lf_out (rw := rw') (rr := []) (vs := vs) hl1 hk1 n1
    have hst : Stay c scanL (psRegion c :: ownT c F B V G ts s O l) st.data st1.data := Kp.stayT K hE b hYs rfl
    have e := of_decide_eq_true (tst hl1.2.1.1).symm
    have eo : onesM c.a s l = [rg x] := by rw [ones_eq, ← e, hacc]; exact List.mergeSort_singleton _
    have m1 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n1a rfl
    have m2 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n1b rfl
    refine ⟨⟨σ', h.step hE (by omega) K.body hst⟩, hl1.2.2, by rw [eo]; exact Nat.le_of_ble_eq_true rfl, show 4 < 2 ^ 63 by decide, hptr, by rw [eo]; exact hrg m1 m2, ⟨g1, g2, g3, g4, g5, g6.trans r7, g7, g8, g9, g10, g11, g12, g13, g14, trivial⟩, by rw [eo]; exact g15, ?_⟩
    have u1 : FW c st1.data 16 (p + BitVec.ofInt 64 0).toNat := u1
    rwa [add_zero0] at u1
  · obtain ⟨K, ⟨g1, g2, g3, g4, -⟩, ⟨u1, u2, u3, u4, -⟩⟩ := lf_out (rw := rw') (rr := []) (vs := vs) hl1 hk1 n2
    have hst : Stay c scanL (psRegion c :: ownT c F B V G ts s O l) st.data st1.data := Kp.stayT K hE b hYs rfl
    have hst' : Stay c [(16, 24), (2080, 2104), (144, 152)] (psRegion c :: ownT c F B V G ts s O l) st.data st1.data := Kp.stayT K hE b hYs rfl
    have e := of_decide_eq_false (tst hl1.2.1.1).symm
    have m1 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n2a rfl
    have m2 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n2b rfl
    have fw : ∀ {o v}, FW c st.data o v → clear [(16, 24), (2080, 2104), (144, 152)] o = true → o + 8 ≤ 2528 → FW c st1.data o v := fun h h1 ho ↦ hst'.fw h h1 ho
    have u1 : FW c st1.data 16 (p + BitVec.ofInt 64 0).toNat := u1
    have u3 : FW c st1.data 2088 (p + BitVec.ofInt 64 0).toNat := u3
    rw [add_zero0] at u1 u3
    refine ⟨⟨⟨σ', h.step hE (by omega) K.body hst⟩, show 4 ≤ 4 ∧ 16 * 4 < 2 ^ 63 by decide, hptr, by rw [hacc]; exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩, by rw [hacc]; exact hrg m1 m2, ?_, u2, u3, by rw [hacc]; exact u4⟩, hl1.2.2, by omega, g1.trans r6, g2.trans r7, g3, g4, u1⟩
    exact ⟨fw w1 rfl (by omega), fw w2 rfl (by omega), fw w3 rfl (by omega), fw w4 rfl (by omega), fw w5 rfl (by omega), fw w6 rfl (by omega), fw w7 rfl (by omega), fw w8 rfl (by omega), fw w9 rfl (by omega), fw w10 rfl (by omega), trivial⟩

end

#guard_axioms first_step

end

end ProverAsm.Bus.X64.Balance.Trees
