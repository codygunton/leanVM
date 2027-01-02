module

public import ProverAsm.Bus.X64.Balance.Trees.First
import all ProverAsm.Bus.X64.Balance.Trees.T1Cuts
public import ProverAsm.Bus.X64.Balance.Runs.TaskCalls
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.ProductsInto.Kernel.Reduce
import ProverAsm.Heavy

/-!
# More ranges of a side (x86-64)

At 3231 the code looks at block `j` (`more_step`): it gives no range, or one to push, first with room made for it if the buffer is full. `AtPush` is the push (3256), `push_step` its step.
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

@[expose] public section

/-- **Block `j` gives one more range, and the buffer has room** (3256), or the code is to note the buffer's new address (`i = 3254`). -/
structure AtPush [Host] (i : Nat) (k : Nat) (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (O : Nat → BitVec 64 × Nat) (l j : Nat) (b : BitVec 64 × Nat) (st : MachineState) : Prop where
  rng : Rng c F B V G ts s sp lines O l (acc c.a s l j) b st.data
  pc : st.pc = Host.addrOf (k + i)
  more : j < (lbsOf c.a s).length
  one : isOne l (lbsOf c.a s)[j] = true
  room : (acc c.a s l j).length < b.2
  rbx : reg st.data .rbx = N (lbsOf c.a s)[j].offset
  r13 : reg st.data .r13 = N (lbsOf c.a s)[j].rows
  r15 : reg st.data .r15 = N (lbsOf c.a s)[j].kappa
  r14 : reg st.data .r14 = off B.buf.1 (88 * (j + 1))
  rbp : reg st.data .rbp = N l
  r12 : reg st.data .r12 = N (3 * l)
  ptr : i = 3256 → FW c st.data 16 b.1.toNat

/-! ## The walks' facts -/

def cNext : SBool := .cmp .eq .W64 (.ptr 1 88) (va 0)
def cRoom : SBool := .not (.cmp .eq .W64 (va 5) (va 6))

def W4 (l : Nat) : Prop := ∃ S0 S1 S2 S3 S4 S5 S6 S7, run code jtT [3231, 3256, 3272] (q4 l).i (q4 l).S = some [⟨[(cNext, true), (cSd 1 l, true)], S0, .at 3272⟩, ⟨[(cNext, false), (cSd 1 l, true)], S1, .at 3231⟩,
    ⟨[(cNext, true), (cSm 3, true), (cSd 1 l, false)], S2, .at 3272⟩, ⟨[(cNext, false), (cSm 3, true), (cSd 1 l, false)], S3, .at 3231⟩,
    ⟨[(cNext, true), (cFl 4 3, true), (cSm 3, false), (cSd 1 l, false)], S4, .at 3272⟩, ⟨[(cNext, false), (cFl 4 3, true), (cSm 3, false), (cSd 1 l, false)], S5, .at 3231⟩,
    ⟨[(cRoom, true), (cFl 4 3, false), (cSm 3, false), (cSd 1 l, false)], S6, .at 3256⟩, ⟨[(cRoom, false), (cFl 4 3, false), (cSm 3, false), (cSd 1 l, false)], S7, .call coreReserveSym 3254⟩] ∧
  ([S0, S1, S2, S3, S4, S5].all fun S ↦ lfOk [88] 1 (q4 l) 8 [] [(.r12, .reg .r12), (.rbp, .lit l), (.r14, .ptr 1 88), (.rdx, va 0)] [] S) = true ∧
  lfOk [88] 1 (q4 l) 8 [] [(.rbx, va 2), (.r13, va 4), (.r15, .bin .and .W32 (va 3) (.lit 63)), (.r14, .ptr 1 88), (.rbp, .lit l), (.r12, .reg .r12)] [] S6 = true ∧
  lfOk [88] 1 (q4 l) 0 [(0, 0, 8)] [(.rbx, va 2), (.r13, va 4), (.r15, .bin .and .W32 (va 3) (.lit 63)), (.r14, .ptr 1 88), (.rbp, .lit l), (.r12, .reg .r12), (.rdi, .ptr 0 2088), (.rsi, va 5), (.rdx, .lit 1), (.rcx, .lit 8), (.r8, .lit 16)] [] S7 = true

def W5 : Prop := ∃ S0, run code jtT [3256] q5.i q5.S = some [⟨[], S0, .at 3256⟩] ∧
  lfOk [] 0 q5 8 [(0, 24, 32)] [(.rbx, .reg .rbx), (.r13, .reg .r13), (.r15, .reg .r15), (.r14, .reg .r14), (.rbp, .reg .rbp), (.r12, .reg .r12)] [(16, va 0)] S0 = true

def cMore : SBool := .not (.cmp .eq .W64 (va 3) (va 6))

def W6 : Prop := ∃ S0 S1, run code jtT [3231, 3272] q6.i q6.S = some [⟨[(cMore, true)], S0, .at 3231⟩, ⟨[(cMore, false)], S1, .at 3272⟩] ∧
  (lfOk [16] 1 q6 8 [(1, 0, 16), (0, 152, 160), (0, 2104, 2112)] [(.r14, va 3), (.rdx, va 6), (.rbp, .reg .rbp), (.r12, .reg .r12)] [(144, .bin .add .W64 (va 4) (.lit 1))] S0 && hasWord q6 S0 1 0 (sFrom 0 1) && hasWord q6 S0 1 8 (sTo 0 2)) = true ∧
  (lfOk [16] 1 q6 8 [(1, 0, 16), (0, 152, 160), (0, 2104, 2112)] [(.r14, va 3), (.r12, .reg .r12)] [(144, .bin .add .W64 (va 4) (.lit 1))] S1 && hasWord q6 S1 1 0 (sFrom 0 1) && hasWord q6 S1 1 8 (sTo 0 2)) = true

end

public section

theorem w4_ok : ∀ l < 3, W4 l
  | 0, _ => ⟨_, _, _, _, _, _, _, _, y4_0, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 1, _ => ⟨_, _, _, _, _, _, _, _, y4_1, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 2, _ => ⟨_, _, _, _, _, _, _, _, y4_2, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem w5_ok : W5 := ⟨_, y5, by decide +kernel⟩
theorem w6_ok : W6 := ⟨_, _, y6, by decide +kernel, by decide +kernel⟩

theorem shl4_N (a : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * a) := by
  rw [ProverAsm.Bus.X64.ProductsInto.Kernel.shl64 _ (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The ranges in a buffer that got new bytes of the old one. -/
theorem ranges_moved {d d' : DataMem} {p p' : BitVec 64} {rs : List (Nat × Nat)} {n : Nat} (h : RangesAt d p rs) (hb : BytesAt d' p' (bytesOf d p n)) (hl : 16 * rs.length ≤ n) (hn : p'.toNat + n ≤ 2 ^ 64) : RangesAt d' p' rs :=
  ⟨show _ ≤ _ by omega, fun i hi ↦ ⟨UsizeAt.of_bytesOf hb (by omega) (h.2 i hi).1, UsizeAt.of_bytesOf hb (by omega) (h.2 i hi).2⟩⟩

section
variable [Host] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' σ'' : RtState} {lines : Nat → BitVec 64 × Nat} {O : Nat → BitVec 64 × Nat} {s0 st : MachineState} {k l j i : Nat} {b : BitVec 64 × Nat}
  {rs : List (Nat × Nat)} {m m' : MachineData}

/-- The ranges' buffer is held. -/
theorem Rng.held (h : Rng c F B V G ts s sp lines O l rs b m) : (b.1, 16 * b.2) ∈ vb 16 b := by
  have := h.cap.1
  unfold vb
  rw [ite_eq_right (by omega)]
  exact List.mem_singleton_self _

/-- The state of the ranges across a walk that writes in the frame alone, and none of its words. -/
theorem Rng.keep (hE : AtEntry c) (h : Rng c F B V G ts s sp lines O l rs b m) (hl : l < 3) (hb : Body c σ'' lines (ownT c F B V G ts s O l ++ vb 16 b) 0 m') {L : List (Nat × Nat)} (hs : Stay c L (psRegion c :: (ownT c F B V G ts s O l ++ vb 16 b)) m m')
    (hL : (L.all fun r ↦ Nat.ble r.2 r.1 || scanL.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) (hw : ([8, 48, 96, 104, 112, 136, 144, 160, 184, 192, 608, 2080, 2088].all fun o ↦ clear L o) = true) : Rng c F B V G ts s sp lines O l rs b m' := by
  obtain ⟨⟨σ1, h1⟩, h2, h3, h4, h5, h6, h7, h8, h9⟩ := id h
  have cl : ∀ o ∈ [8, 48, 96, 104, 112, 136, 144, 160, 184, 192, 608, 2080, 2088], clear L o = true := fun o ho ↦ List.all_eq_true.mp hw o ho
  refine ⟨⟨σ'', h1.keep hE (by omega) hb ⟨hs.fr.mono hL, hs.own⟩⟩, h2, h3, h4, rangesAt_keep h5 (hs.held (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ h.held), rfl, Nat.mul_le_mul_left _ h4.2⟩)), ?_, hs.fw h7 (cl _ (by decide)) (by omega),
    hs.fw h8 (cl _ (by decide)) (by omega), hs.fw h9 (cl _ (by decide)) (by omega)⟩
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, -⟩ := h6
  exact ⟨hs.fw w1 (cl 136 (by decide)) (by omega), hs.fw w2 (cl 184 (by decide)) (by omega), hs.fw w3 (cl 96 (by decide)) (by omega), hs.fw w4 (cl 112 (by decide)) (by omega), hs.fw w5 (cl 48 (by decide)) (by omega), hs.fw w6 (cl 8 (by decide)) (by omega),
    hs.fw w7 (cl 104 (by decide)) (by omega), hs.fw w8 (cl 608 (by decide)) (by omega), hs.fw w9 (cl 192 (by decide)) (by omega), hs.fw w10 (cl 160 (by decide)) (by omega), trivial⟩

/-- **The range is pushed.** -/
theorem push_step (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (h : AtPush 3256 k c F B V G ts s sp lines O l j b st) (hl : l < 3) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (AtSome k c F B V G ts s sp lines O l (j + 1) b st' ∨ AtFound k c F B V G ts s sp lines O l b st') ∧ Reaches s0 st') st := by
  obtain ⟨hR, hpc, hj, hone, hroom, r1, r2, r3, r4, r5, r6, w16⟩ := h
  have hheld := hR.held
  obtain ⟨⟨σ', h⟩, hcap, hptr, hlen, hrs, ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, -⟩, wc, wp, wl⟩ := hR
  have w16 := w16 rfl
  have bd := h.body
  obtain ⟨S0, S1, hw, n1, n2⟩ := w6_ok
  simp only [Bool.and_eq_true] at n1 n2
  obtain ⟨⟨n1, n1a⟩, n1b⟩ := n1
  obtain ⟨⟨n2, n2a⟩, n2b⟩ := n2
  obtain ⟨hn, -⟩ := h.num
  obtain ⟨hg1, hg2⟩ := rg_lt hE h hj hone
  obtain ⟨-, -, -, -, -, f6, f7, f8⟩ := h.block hE hj
  have hY : (b.1, 16 * b.2) ∈ ownT c F B V G ts s O l ++ vb 16 b := List.mem_append_right _ hheld
  have hbw : b.1.toNat + 16 * b.2 < 2 ^ 64 := (own_live bd.call hY).2.2.2.2.2
  let x := (lbsOf c.a s)[j]
  obtain ⟨n, hl0⟩ : ∃ n, (acc c.a s l j).length = n := ⟨_, rfl⟩
  rw [hl0] at hroom wl
  have hnb : n < b.2 := hroom
  let vs : List (BitVec 64) := [N x.offset, N x.rows, N x.kappa, off B.buf.1 (88 * (j + 1)), N n, b.1, off B.buf.1 (88 * (lbsOf c.a s).length)]
  let rw' : List (BitVec 64 × Nat) := [(off b.1 (16 * n), 16)]
  have hacc : acc c.a s l (j + 1) = acc c.a s l j ++ [rg x] := acc_push hj hone
  have hlen' : (acc c.a s l (j + 1)).length = n + 1 := by rw [hacc, List.length_append, hl0]; rfl
  obtain ⟨v1, v2⟩ := range_vals (o := x.offset) (r := x.rows) f7
  have hYs : ∀ r ∈ rw', ∃ y ∈ vb 16 b, ∀ q, InRange r.1 r.2 q → InRange y.1 y.2 q := fun r hr ↦ ⟨_, hheld, fun q hq ↦ by
    obtain rfl := List.mem_singleton.mp hr
    have e : (off b.1 (16 * n)).toNat = b.1.toNat + 16 * n := toNat_add_ofNat _ _ (by omega)
    have := (inRange_iff (show (off b.1 (16 * n)).toNat + 16 ≤ 2 ^ 64 by omega)).mp hq
    exact (inRange_iff (show b.1.toNat + 16 * b.2 ≤ 2 ^ 64 by omega)).mpr (by omega)⟩
  have tst : ∀ {r}, (!CmpOp.eq.apply .W64 (off B.buf.1 (88 * (j + 1))) (off B.buf.1 (88 * (lbsOf c.a s).length))) = r → r = decide (j + 1 ≠ (lbsOf c.a s).length) := fun {r} h ↦ by
    have h1 := eq_dec (b := !r) (by rw [← h, Bool.not_not])
    rw [← Bool.not_not (b := r), h1, ← decide_not]
    exact decide_eq_decide.mpr (not_congr ((offs_inj (by omega) (by omega)).trans (by omega)))
  have hRng : ∀ {m'}, Kp c σ' lines (ownT c F B V G ts s O l ++ vb 16 b) rw' [(1, 0, 16), (0, 152, 160), (0, 2104, 2112)] 0 st.data m' → WordAt m'.dmem (off (off b.1 (16 * n)) 0) 8 (BinOp.apply .add .W64 (N x.offset) (N x.rows)).toNat →
      WordAt m'.dmem (off (off b.1 (16 * n)) 8) 8 (BinOp.apply .add .W64 (N x.offset) (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (N x.kappa))).toNat → FW c m' 144 (BinOp.apply .add .W64 (N n) (BitVec.ofNat 64 1)).toNat →
      Rng c F B V G ts s sp lines O l (acc c.a s l (j + 1)) b m' ∧ FW c m' 16 b.1.toNat := fun {m'} K h1 h2 h3 ↦ by
    have hst : Stay c scanL (psRegion c :: ownT c F B V G ts s O l) st.data m' := Kp.stayT K hE bd hYs rfl
    have hst' : Stay c [(144, 152), (2096, 2104)] (psRegion c :: ownT c F B V G ts s O l) st.data m' := Kp.stayT K hE bd hYs rfl
    have fw : ∀ {o v}, FW c st.data o v → clear [(144, 152), (2096, 2104)] o = true → o + 8 ≤ 2528 → FW c m' o v := fun h h1 ho ↦ hst'.fw h h1 ho
    rw [v1, ofNat_nat (show x.offset + x.rows < 2 ^ 64 from hg1), off_off] at h1
    rw [v2, ofNat_nat (show x.offset + 2 ^ x.kappa < 2 ^ 64 from hg2), off_off] at h2
    rw [add_N, ofNat_nat (by omega)] at h3
    have heq : Eqs st.data.dmem m'.dmem b.1 (16 * n) := fun i hi ↦ K.off _ (mine_stk hE bd (bs := [(b.1, 16 * b.2)]) (fun y hy ↦ .inr (List.mem_singleton.mp hy ▸ hY)) (List.mem_singleton_self _) (inRange_lt' (by omega))) fun p hp h0 r hr hin ↦ by
      obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hr)
      have e : (off b.1 (16 * n)).toNat = b.1.toNat + 16 * n := toNat_add_ofNat _ _ (by omega)
      have e' : (b.1 + BitVec.ofNat 64 i).toNat = b.1.toNat + i := toNat_add_ofNat _ _ (by omega)
      have := (inRange_iff (show (off b.1 (16 * n)).toNat + 16 ≤ 2 ^ 64 by omega)).mp hin
      omega
    refine ⟨⟨⟨σ', h.step hE (by omega) K.body hst⟩, hcap, hptr, by rw [hlen']; omega, ?_, ?_, fw wc rfl (by omega), fw wp rfl (by omega), by rw [hlen']; exact h3⟩, fw w16 rfl (by omega)⟩
    · rw [hacc]
      exact ranges_push hrs (by rw [hl0]; exact heq) (by rw [hl0]; omega) (by rw [hl0]; exact ProverAsm.Bus.X64.usizeAt_of_wordAt h1 hg1) (by rw [hl0]; exact ProverAsm.Bus.X64.usizeAt_of_wordAt h2 hg2)
    · exact ⟨fw w1 rfl (by omega), fw w2 rfl (by omega), fw w3 rfl (by omega), fw w4 rfl (by omega), fw w5 rfl (by omega), fw w6 rfl (by omega), fw w7 rfl (by omega), fw w8 rfl (by omega), fw w9 rfl (by omega), fw w10 rfl (by omega), trivial⟩
  refine tm_walkG hE bd hS hp rw' [] vs hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact ⟨_, hY, 16 * n, rfl, show 16 * n + 16 ≤ 16 * b.2 by omega, show 0 < 16 by decide⟩) (List.pairwise_singleton _ _)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial⟩
    ⟨fun st1 hl1 hr1 hk1 ↦ .done _ ⟨.inl ?_, hr.trans hr1⟩, fun st1 hl1 hr1 hk1 ↦ .done _ ⟨.inr ?_, hr.trans hr1⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact r1
    · exact r2
    · exact r3
    · exact r4
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨rfl, fw_in wl (ofNat_nat (by omega))⟩
    · exact ⟨rfl, fw_in w16 rfl⟩
    · exact ⟨rfl, fw_in h.stop rfl⟩
  · obtain rfl := List.mem_singleton.mp hy
    show BinOp.apply .add .W64 b.1 (BinOp.apply .shl .W64 (N n) (BitVec.ofNat 64 4)) = off b.1 (16 * n) + BitVec.ofInt 64 0
    exact (congrArg (BinOp.apply .add .W64 b.1) (shl4_N n)).trans ((add_off _ _).trans (add_zero0 _).symm)
  · obtain ⟨K, ⟨g1, g2, g3, g4, -⟩, ⟨u1, -⟩⟩ := lf_out (rw := rw') (rr := []) (vs := vs) hl1 hk1 n1
    have e := of_decide_eq_true (tst hl1.2.1.1).symm
    have m1 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n1a rfl
    have m2 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n1b rfl
    obtain ⟨t1, t2⟩ := hRng K m1 m2 u1
    exact ⟨t1, hl1.2.2, by omega, g3.trans r5, g4.trans r6, g1, g2, t2⟩
  · obtain ⟨K, ⟨g1, g2, -⟩, ⟨u1, -⟩⟩ := lf_out (rw := rw') (rr := []) (vs := vs) hl1 hk1 n2
    have e : j + 1 = (lbsOf c.a s).length := Decidable.of_not_not (of_decide_eq_false (tst hl1.2.1.1).symm)
    have m1 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n2a rfl
    have m2 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n2b rfl
    obtain ⟨t1, -⟩ := hRng K m1 m2 u1
    exact ⟨e ▸ t1, hl1.2.2, g2.trans r6⟩

/-- **The buffer's new address is noted.** -/
theorem note_step (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (h : AtPush 3254 k c F B V G ts s sp lines O l j b st) (hl : l < 3) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtPush 3256 k c F B V G ts s sp lines O l j b st' ∧ Reaches s0 st') st := by
  obtain ⟨hR, hpc, hj, hone, hroom, r1, r2, r3, r4, r5, r6, -⟩ := h
  obtain ⟨σ', h⟩ := hR.tr
  obtain ⟨S0, hw, n1⟩ := w5_ok
  refine tm_walk hE h.body hS hp [] [] [b.1] hw hpc rfl rfl (Nat.zero_le _) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun y hy ↦ by obtain rfl := List.mem_singleton.mp hy; exact ⟨rfl, fw_in hR.wPtr rfl⟩) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial⟩
    ⟨fun st1 hl1 hr1 hk1 ↦ .done _ ⟨?_, hr.trans hr1⟩, trivial⟩
  obtain ⟨K, ⟨g1, g2, g3, g4, g5, g6, -⟩, ⟨u1, -⟩⟩ := lf_out (rw := []) (rr := []) (vs := [b.1]) hl1 hk1 n1
  have hst : Stay c [(16, 24)] (psRegion c :: (ownT c F B V G ts s O l ++ vb 16 b)) st.data st1.data := K.stay0 hE h.body (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
  exact ⟨hR.keep hE hl K.body hst rfl rfl, hl1.2.2, hj, hone, hroom, g1.trans r1, g2.trans r2, g3.trans r3, g4.trans r4, g5.trans r5, g6.trans r6, fun _ ↦ u1⟩

end

#guard_axioms push_step
#guard_axioms note_step

end

end ProverAsm.Bus.X64.Balance.Trees
