module

public import ProverAsm.Bus.X64.Balance.Trees.More
import all ProverAsm.Bus.X64.Balance.Trees.T1Cuts
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Heavy

/-!
# A side's scan for ranges (x86-64)

`more_step`: block `j` after the first range. `side_scan`: from a side's head (3147) the run comes to the side's end (3130) with at most one range, or to 3272 with all of them, or an allocation was refused.
-/

namespace ProverAsm.Bus.X64.Balance.Trees

open LeanVM.Parameters LeanVM.Prover
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Bus.X64.Balance.Serial ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Model.Bus.Leaves (LeafBlock)
open ProverAsm.Model.Bus.Stages (BusState)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Statement.RawVec (coreReserveSym RawVecAt)
open LeanVM.Protocol.Compile (Sponge)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

public section

section
variable [Host] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' σ'' : RtState} {lines : Nat → BitVec 64 × Nat} {O : Nat → BitVec 64 × Nat} {s0 st : MachineState} {k l j i : Nat} {b : BitVec 64 × Nat}
  {rs : List (Nat × Nat)} {m m' : MachineData}


/-- **A block after the first range.** -/
theorem more_step {Sr kr kg : Nat} (hp : Placed code k) (hE : AtEntry c) (hSr : Sr + 2592 ≤ c.S) (hj' : ∃ calls, leafJobAllocs calls) (hpr : Placed ProverX64V3Clmul.Runtime.ReserveCore.code kr) (hpg : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kg)
    (hmal : MallocSpec c.rt Sr) (hre : ReallocSpec c.rt Sr) (h : AtSome k c F B V G ts s sp lines O l j b st) (hl : l < 3) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ BalanceRefused k s0 st' ∨ (AtSome k c F B V G ts s sp lines O l (j + 1) b st' ∨ AtFound k c F B V G ts s sp lines O l b st' ∨ AtPush 3256 k c F B V G ts s sp lines O l j b st' ∨ ∃ b', AtPush 3254 k c F B V G ts s sp lines O l j b' st') ∧ Reaches s0 st') st := by
  obtain ⟨hR, hpc, hj, r1, r2, r3, r4, w16⟩ := h
  obtain ⟨σ', h⟩ := hR.tr
  have bd := h.body
  obtain ⟨S0, S1, S2, S3, S4, S5, S6, S7, hw, n1, n2, n3⟩ := w4_ok l hl
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at n1
  obtain ⟨hn, hown⟩ := h.num
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := h.block hE hj
  have hcap := hR.cap
  have hlen := hR.len
  obtain ⟨n, hl0⟩ : ∃ n, (acc c.a s l j).length = n := ⟨_, rfl⟩
  have hnj : n ≤ j := hl0 ▸ acc_len
  have wl := hR.wLen
  rw [hl0] at hlen wl
  let x := (lbsOf c.a s)[j]
  let vs : List (BitVec 64) := [off B.buf.1 (88 * (lbsOf c.a s).length), N x.side, N x.offset, N x.kappa, N x.rows, N n, N b.2]
  let rw' : List (BitVec 64 × Nat) := [(off B.buf.1 (88 * j), 88)]
  let E := (q4 l).envAt k (gh c.m0 (rw' ++ []) vs) st.data
  have kHold : ∀ {cs S stp}, lfOk [88] 1 (q4 l) 8 [] [(.r12, .reg .r12), (.rbp, .lit l), (.r14, .ptr 1 88), (.rdx, va 0)] [] S = true → ∀ st1, (⟨cs, S, stp⟩ : Leaf).Holds E k st1 →
      (∀ {o δ' : Nat} (lim : List (Nat × Nat × Nat)), S.reg .rsp = some (.ptr 0 (o : Int)) → o + δ' = 8 → writesWithin S lim = true → limOk [88] 1 lim = true → Kp c σ' lines (ownT c F B V G ts s O l ++ vb 16 b) rw' lim δ' st.data st1.data) →
      Rng c F B V G ts s sp lines O l (acc c.a s l j) b st1.data ∧ FW c st1.data 16 b.1.toNat ∧ reg st1.data .r12 = N (3 * l) ∧ reg st1.data .rbp = N l ∧ reg st1.data .r14 = off B.buf.1 (88 * (j + 1)) ∧ reg st1.data .rdx = off B.buf.1 (88 * (lbsOf c.a s).length) :=
    fun hk st1 hl1 hk1 ↦ by
      obtain ⟨K, ⟨g1, g2, g3, g4, -⟩, -⟩ := lf_out (rw := rw') (rr := []) (vs := vs) hl1 hk1 hk
      have hst : Stay c [] (psRegion c :: (ownT c F B V G ts s O l ++ vb 16 b)) st.data st1.data := K.stay0 hE bd (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
      exact ⟨hR.keep hE hl K.body hst rfl rfl, hst.fw w16 rfl (by omega), g1.trans r2, g2, g3.trans (off_off _ _ 88), g4⟩
  have kNext : ∀ {cs S}, lfOk [88] 1 (q4 l) 8 [] [(.r12, .reg .r12), (.rbp, .lit l), (.r14, .ptr 1 88), (.rdx, va 0)] [] S = true → isOne l x = false → j + 1 ≠ (lbsOf c.a s).length → ∀ st1, (⟨cs, S, .at 3231⟩ : Leaf).Holds E k st1 →
      (∀ {o δ' : Nat} (lim : List (Nat × Nat × Nat)), S.reg .rsp = some (.ptr 0 (o : Int)) → o + δ' = 8 → writesWithin S lim = true → limOk [88] 1 lim = true → Kp c σ' lines (ownT c F B V G ts s O l ++ vb 16 b) rw' lim δ' st.data st1.data) →
      AtSome k c F B V G ts s sp lines O l (j + 1) b st1 := fun hk hx e st1 hl1 hk1 ↦ by
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := kHold hk st1 hl1 hk1
    exact ⟨(acc_skip hj hx).symm ▸ t1, hl1.2.2, by omega, t4, t3, t5, t6, t2⟩
  have kLast : ∀ {cs S}, lfOk [88] 1 (q4 l) 8 [] [(.r12, .reg .r12), (.rbp, .lit l), (.r14, .ptr 1 88), (.rdx, va 0)] [] S = true → isOne l x = false → j + 1 = (lbsOf c.a s).length → ∀ st1, (⟨cs, S, .at 3272⟩ : Leaf).Holds E k st1 →
      (∀ {o δ' : Nat} (lim : List (Nat × Nat × Nat)), S.reg .rsp = some (.ptr 0 (o : Int)) → o + δ' = 8 → writesWithin S lim = true → limOk [88] 1 lim = true → Kp c σ' lines (ownT c F B V G ts s O l ++ vb 16 b) rw' lim δ' st.data st1.data) →
      AtFound k c F B V G ts s sp lines O l b st1 := fun hk hx e st1 hl1 hk1 ↦ by
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := kHold hk st1 hl1 hk1
    exact ⟨e ▸ (acc_skip hj hx).symm ▸ t1, hl1.2.2, t3⟩
  have tl : ∀ {r}, cNext.eval E = r → r = decide (j + 1 = (lbsOf c.a s).length) := fun {r} h ↦ by
    have h : CmpOp.eq.apply .W64 (off (off B.buf.1 (88 * j)) 88) (off B.buf.1 (88 * (lbsOf c.a s).length)) = r := h
    rw [off_off] at h
    rw [eq_dec h]
    exact decide_eq_decide.mpr ((offs_inj (by omega) (by omega)).trans (by omega))
  have ts' : ∀ {r}, (cSd 1 l).eval E = r → r = decide (x.side ≠ l) := fun h ↦ side_dec (show x.side < 2 ^ 64 by have : x.side < 3 := f5; omega) (by omega) h
  have tm' : ∀ {r}, (cSm 3).eval E = r → r = decide (x.kappa < 4) := fun h ↦ small_dec (show x.kappa < 2 ^ 64 by have : x.kappa < 60 := f7; omega) h
  have tf : ∀ {r}, (cFl 4 3).eval E = r → r = decide (2 ^ x.kappa ≤ x.rows) := fun h ↦ full_dec f8 f7 h
  have tc : ∀ {r}, cRoom.eval E = r → r = decide (n ≠ b.2) := fun h ↦ side_dec (by omega) (by omega) h
  have hone : (cFl 4 3).eval E = false → (cSm 3).eval E = false → (cSd 1 l).eval E = false → isOne l x = true := fun h1 h2 h3 ↦ isOne_yes (by simpa using (ts' h3).symm) (by simpa using (tm' h2).symm) (by simpa using (tf h1).symm)
  have hk63 : BinOp.apply .and .W32 (N x.kappa) (BitVec.ofNat 64 63) = N x.kappa := and63 _ f7
  refine tm_walk hE bd (by omega) hp rw' [] vs hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact hown j hj) (List.pairwise_singleton _ _) (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp' ↦ ?_)
    (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st1 hl1 hr1 hk1 ↦ .done _ (.inr ⟨.inr (.inl (kLast n1.1 (isOne_side (of_decide_eq_true (ts' hl1.2.1.2.1).symm)) (of_decide_eq_true (tl hl1.2.1.1).symm) st1 hl1 hk1)), hr.trans hr1⟩),
      fun st1 hl1 hr1 hk1 ↦ .done _ (.inr ⟨.inl (kNext n1.2.1 (isOne_side (of_decide_eq_true (ts' hl1.2.1.2.1).symm)) (of_decide_eq_false (tl hl1.2.1.1).symm) st1 hl1 hk1), hr.trans hr1⟩),
      fun st1 hl1 hr1 hk1 ↦ .done _ (.inr ⟨.inr (.inl (kLast n1.2.2.1 (isOne_small (of_decide_eq_true (tm' hl1.2.1.2.1).symm)) (of_decide_eq_true (tl hl1.2.1.1).symm) st1 hl1 hk1)), hr.trans hr1⟩),
      fun st1 hl1 hr1 hk1 ↦ .done _ (.inr ⟨.inl (kNext n1.2.2.2.1 (isOne_small (of_decide_eq_true (tm' hl1.2.1.2.1).symm)) (of_decide_eq_false (tl hl1.2.1.1).symm) st1 hl1 hk1), hr.trans hr1⟩),
      fun st1 hl1 hr1 hk1 ↦ .done _ (.inr ⟨.inr (.inl (kLast n1.2.2.2.2.1 (isOne_full (of_decide_eq_true (tf hl1.2.1.2.1).symm)) (of_decide_eq_true (tl hl1.2.1.1).symm) st1 hl1 hk1)), hr.trans hr1⟩),
      fun st1 hl1 hr1 hk1 ↦ .done _ (.inr ⟨.inl (kNext n1.2.2.2.2.2 (isOne_full (of_decide_eq_true (tf hl1.2.1.2.1).symm)) (of_decide_eq_false (tl hl1.2.1.1).symm) st1 hl1 hk1), hr.trans hr1⟩),
      fun st1 hl1 hr1 hk1 ↦ .done _ (.inr ⟨.inr (.inr (.inl ?_)), hr.trans hr1⟩), fun st1 hl1 hr1 hk1 ↦ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact r3.trans (BitVec.add_zero _).symm
    · exact r4
    · exact r1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, (ofNat_nat (show x.side < 2 ^ 64 by have : x.side < 3 := f5; omega)).symm ▸ f1⟩
    · exact ⟨rfl, (ofNat_nat (show x.offset < 2 ^ 64 from Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_trans f6 (by decide)))).symm ▸ f2⟩
    · exact ⟨rfl, (ofNat_nat (show x.kappa < 2 ^ 64 by have : x.kappa < 60 := f7; omega)).symm ▸ f3⟩
    · exact ⟨rfl, (ofNat_nat f8).symm ▸ f4⟩
    · exact ⟨rfl, fw_in wl (ofNat_nat (by omega))⟩
    · exact ⟨rfl, fw_in hR.wCap (ofNat_nat (by omega))⟩
  · -- the buffer has room
    obtain ⟨K, ⟨g1, g2, g3, g4, g5, g6, -⟩, -⟩ := lf_out (rw := rw') (rr := []) (vs := vs) hl1 hk1 n2
    have hst : Stay c [] (psRegion c :: (ownT c F B V G ts s O l ++ vb 16 b)) st.data st1.data := K.stay0 hE bd (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
    have e : n ≠ b.2 := of_decide_eq_true (tc hl1.2.1.1).symm
    exact ⟨hR.keep hE hl K.body hst rfl rfl, hl1.2.2, hj, hone hl1.2.1.2.1 hl1.2.1.2.2.1 hl1.2.1.2.2.2.1, by rw [hl0]; omega, g1, g2, g3.trans hk63, g4.trans (off_off _ _ 88), g5, g6.trans r2, fun _ ↦ hst.fw w16 rfl (by omega)⟩
  · -- the buffer is full
    obtain ⟨K, ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, -⟩, -⟩ := lf_out (rw := rw') (rr := []) (vs := vs) hl1 hk1 n3
    have hst : Stay c [(0, 0)] (psRegion c :: (ownT c F B V G ts s O l ++ vb 16 b)) st.data st1.data := K.stay0 hE bd (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
    have e : n = b.2 := Decidable.of_not_not (of_decide_eq_false (tc hl1.2.1.1).symm)
    have hones := hone hl1.2.1.2.1 hl1.2.1.2.2.1 hl1.2.1.2.2.2.1
    let hv : VecHdr := ⟨N b.2, b.1⟩
    have hvc : hv.cap.toNat = b.2 := ofNat_nat (by omega)
    have hvb : hv.block 16 = vb 16 b := by rw [← vb_hdr]; exact congrArg (vb 16) (Prod.ext rfl hvc)
    have hbd1 : Body c σ' lines (hv.block 16 ++ ownT c F B V G ts s O l) 8 st1.data := by rw [hvb]; exact K.body.perm List.perm_append_comm
    have hraw : RawVecAt st1.data.dmem (bf c.m0 2080) hv := ⟨by rw [hvc]; exact hst.fw hR.wCap rfl (by omega), by
      show WordAt _ (off (bf c.m0 2080) 8) 8 _
      rw [bf_off]
      exact hst.fw hR.wPtr rfl (by omega)⟩
    have hrng1 : RangesAt st1.data.dmem b.1 (acc c.a s l j) := rangesAt_keep hR.ranges (hst.held (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ hR.held), rfl, Nat.mul_le_mul_left _ hR.len.2⟩))
    refine Body.reserve (k := k) (n := 1) (o := 2080) (size := 16) (h := hv) hj' hpr hpg hmal hre hE hbd1 hSr hl1.2.2.1 (by decide) (g7.trans (ProverAsm.Whir.Open.frame_slot (m0 := c.m0) (F := 2456) (n := 64) 2080)) (g8.trans (congrArg N e)) (by rw [g9]; rfl) (by rw [g10]; rfl)
      (by rw [g11]; rfl) hraw (by decide) (by rw [hvc]; omega) (hr.trans hr1) (fun st' h ↦ .inl h) fun σ2 h' st2 hpc2 hb2 hs2 hsv hraw2 hcap2 hsz2 hal2 hby2 hr2 ↦ .done _ (.inr ⟨.inr (.inr (.inr ⟨(h'.ptr, h'.cap.toNat), ?_⟩)), hr2⟩)
    rw [hvc] at hcap2 hby2
    have hb2' : Body c σ2 lines (ownT c F B V G ts s O l ++ vb 16 (h'.ptr, h'.cap.toNat)) 0 st2.data := by rw [vb_hdr]; exact hb2.perm List.perm_append_comm
    have hs2' : Stay c [(2080, 2096)] (psRegion c :: ownT c F B V G ts s O l) st1.data st2.data := hs2
    have hsT : Stay c [(0, 0), (2080, 2096)] (psRegion c :: ownT c F B V G ts s O l) st.data st2.data :=
      ⟨hst.fr.trans hs2'.fr, (hst.own.sub fun _ hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hb)).trans hs2'.own⟩
    have hmem : (h'.ptr, 16 * h'.cap.toNat) ∈ ownT c F B V G ts s O l ++ vb 16 (h'.ptr, h'.cap.toNat) := List.mem_append_right _ (by
      unfold vb
      rw [ite_eq_right (show ¬ h'.cap.toNat = 0 by omega)]
      exact List.mem_singleton_self _)
    obtain ⟨-, -, m1, -, -, m2⟩ := own_live hb2'.call hmem
    have m2 : h'.ptr.toNat + 16 * h'.cap.toNat < 2 ^ 64 := m2
    have fw : ∀ {o v}, FW c st.data o v → clear [(0, 0), (2080, 2096)] o = true → o + 8 ≤ 2528 → FW c st2.data o v := fun h h1 ho ↦ hsT.fw h h1 ho
    have hp2 : FW c st2.data 2088 h'.ptr.toNat := by
      have := hraw2.2
      rwa [show bf c.m0 2080 + 8#64 = bf c.m0 2088 from bf_off c.m0 2080 8] at this
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, -⟩ := hR.sav
    exact ⟨⟨⟨σ2, h.step hE (by omega) hb2' ⟨hsT.fr.mono rfl, hsT.own⟩⟩, ⟨show 4 ≤ h'.cap.toNat by omega, hsz2⟩, ⟨m1, hal2⟩, ⟨hR.len.1, show _ ≤ h'.cap.toNat by rw [hl0]; omega⟩, ranges_moved hrng1 hby2 (Nat.mul_le_mul_left 16 hR.len.2) (show h'.ptr.toNat + 16 * b.2 ≤ 2 ^ 64 by omega),
      ⟨fw w1 rfl (by omega), fw w2 rfl (by omega), fw w3 rfl (by omega), fw w4 rfl (by omega), fw w5 rfl (by omega), fw w6 rfl (by omega), fw w7 rfl (by omega), fw w8 rfl (by omega), fw w9 rfl (by omega), fw w10 rfl (by omega), trivial⟩, hraw2.1, hp2,
      fw hR.wLen rfl (by omega)⟩, hpc2.trans hl1.2.2.2, hj, hones, show _ < h'.cap.toNat by rw [hl0]; omega, (hsv _ rfl).trans g1, (hsv _ rfl).trans g2, (hsv _ rfl).trans (g3.trans hk63), (hsv _ rfl).trans (g4.trans (off_off _ _ 88)), (hsv _ rfl).trans g5,
      (hsv _ rfl).trans (g6.trans r2), fun h ↦ absurd h (by decide)⟩

/-- Where the scan of side `l` ends: no more than one range, or all in a buffer, or a refused allocation. -/
@[expose] def ScanOut (k : Nat) (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (O : Nat → BitVec 64 × Nat) (l : Nat) (s0 st : MachineState) : Prop :=
  BalanceRefused k s0 st ∨ (∃ b, AtEnd k c F B V G ts s sp lines O l b st ∨ AtFound k c F B V G ts s sp lines O l b st) ∧ Reaches s0 st

section
variable {Sr kr kg : Nat} (hp : Placed code k) (hE : AtEntry c) (hSr : Sr + 2592 ≤ c.S) (hj' : ∃ calls, leafJobAllocs calls) (hpr : Placed ProverX64V3Clmul.Runtime.ReserveCore.code kr) (hpg : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kg)
  (hmal : MallocSpec c.rt Sr) (hre : ReallocSpec c.rt Sr) (hl : l < 3)
include hp hE hSr hj' hpr hpg hmal hre hl

theorem some_run : ∀ (d j : Nat) (b : BitVec 64 × Nat) (st : MachineState), (lbsOf c.a s).length - j ≤ d → AtSome k c F B V G ts s sp lines O l j b st → Reaches s0 st →
    Eventually (step1 Host.exe) (ScanOut k c F B V G ts s sp lines O l s0) st := by
  intro d
  induction d with
  | zero => exact fun j b st hd h _ ↦ absurd h.more (by omega)
  | succ d ih =>
    intro j b st hd h hr
    have push : ∀ b st, AtPush 3256 k c F B V G ts s sp lines O l j b st → Reaches s0 st → Eventually (step1 Host.exe) (ScanOut k c F B V G ts s sp lines O l s0) st := fun b st h hr ↦
      (push_step hp hE (by omega) h hl hr).bind fun st' ⟨h, hr⟩ ↦ h.elim (fun h ↦ ih (j + 1) b st' (by omega) h hr) fun h ↦ .done _ (.inr ⟨⟨b, .inr h⟩, hr⟩)
    refine (more_step hp hE hSr hj' hpr hpg hmal hre h hl hr).bind fun st' h ↦ h.elim (fun h ↦ .done _ (.inl h)) fun ⟨h, hr⟩ ↦ ?_
    rcases h with h | h | h | ⟨b', h⟩
    · exact ih (j + 1) b st' (by omega) h hr
    · exact .done _ (.inr ⟨⟨b, .inr h⟩, hr⟩)
    · exact push b st' h hr
    · exact (note_step hp hE (by omega) h hl hr).bind fun st2 ⟨h, hr⟩ ↦ push b' st2 h hr

theorem none_run : ∀ (d j : Nat) (st : MachineState), (lbsOf c.a s).length - j ≤ d → AtNone k c F B V G ts s sp lines O l j st → Reaches s0 st → Eventually (step1 Host.exe) (ScanOut k c F B V G ts s sp lines O l s0) st := by
  intro d
  induction d with
  | zero => exact fun j st hd h _ ↦ absurd h.2.2.1 (by omega)
  | succ d ih =>
    intro j st hd h hr
    refine (none_step hp hE (by omega) (by omega) hj' hmal h hl hr).bind fun st' h ↦ h.elim (fun h ↦ .done _ (.inl h)) fun ⟨h, hr⟩ ↦ ?_
    rcases h with h | h | ⟨p, h⟩
    · exact ih (j + 1) st' (by omega) h hr
    · exact .done _ (.inr ⟨⟨_, .inl h⟩, hr⟩)
    · exact (first_step hp hE (by omega) h hl hr).bind fun st2 ⟨h, hr⟩ ↦ h.elim (fun h ↦ some_run hp hE hSr hj' hpr hpg hmal hre hl _ (j + 1) (p, 4) st2 (Nat.le_refl _) h hr) fun h ↦ .done _ (.inr ⟨⟨_, .inl h⟩, hr⟩)

/-- **A side from its head to its ranges.** -/
theorem side_scan (h : AtHd k c F B V G ts s sp lines O l st) (hr : Reaches s0 st) : Eventually (step1 Host.exe) (ScanOut k c F B V G ts s sp lines O l s0) st :=
  (head_step hp hE (by omega) h hl hr).bind fun st' ⟨h, hr⟩ ↦ h.elim (fun h ↦ none_run hp hE hSr hj' hpr hpg hmal hre hl _ 0 st' (Nat.le_refl _) h hr) fun h ↦ .done _ (.inr ⟨⟨_, .inl h⟩, hr⟩)

end

end

#guard_axioms more_step
#guard_axioms side_scan

end

end ProverAsm.Bus.X64.Balance.Trees
