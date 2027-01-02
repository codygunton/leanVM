module

public import ProverAsm.Bus.X64.Balance.Trees.Side
import all ProverAsm.Bus.X64.Balance.Trees.T1Cuts
import ProverAsm.Heavy

/-!
# The end of a side (x86-64)

`found_step`: from 3272 two ranges or more go to the sort (3313), one is sorted (3278). `sorted_step`: the saved registers come back (3130). `tree_step`: the side's twelve words are written, and the next side starts (3147), or the last is done (3359).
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

/-- **The ranges of side `l` are to be sorted** (3313). -/
structure AtSort [Host] (k : Nat) (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (O : Nat → BitVec 64 × Nat) (l : Nat) (b : BitVec 64 × Nat) (st : MachineState) : Prop where
  rng : Rng c F B V G ts s sp lines O l (acc c.a s l (lbsOf c.a s).length) b st.data
  two : 2 ≤ (acc c.a s l (lbsOf c.a s).length).length
  pc : st.pc = Host.addrOf (k + 3313)
  r14 : reg st.data .r14 = N b.2
  r12 : reg st.data .r12 = N (3 * l)
  ptr : FW c st.data 16 b.1.toNat

/-- **They are sorted** (3278). -/
structure AtSorted [Host] (k : Nat) (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (O : Nat → BitVec 64 × Nat) (l : Nat) (b : BitVec 64 × Nat) (st : MachineState) : Prop where
  rng : Rng c F B V G ts s sp lines O l (onesM c.a s l) b st.data
  pc : st.pc = Host.addrOf (k + 3278)
  r14 : reg st.data .r14 = N b.2
  r12 : reg st.data .r12 = N (3 * l)
  ptr : FW c st.data 16 b.1.toNat

/-- The buffers of the ranges with side `l`'s. -/
def putO (O : Nat → BitVec 64 × Nat) (l : Nat) (b : BitVec 64 × Nat) (i : Nat) : BitVec 64 × Nat := if i = l then b else O i

def cTwo : SBool := .not (.cmp .ult .W64 (va 2) (.lit 2))

def W7 : Prop := ∃ S0 S1, run code jtT [3278, 3313] q7.i q7.S = some [⟨[(cTwo, true)], S0, .at 3313⟩, ⟨[(cTwo, false)], S1, .at 3278⟩] ∧
  lfOk [] 0 q7 8 [(0, 24, 32)] [(.r14, va 0), (.r12, .reg .r12)] [(16, va 1)] S0 = true ∧ lfOk [] 0 q7 8 [(0, 24, 32)] [(.r14, va 0), (.r12, .reg .r12)] [(16, va 1)] S1 = true

def W8 : Prop := ∃ S0, run code jtT [3130] q8.i q8.S = some [⟨[], S0, .at 3130⟩] ∧
  lfOk [] 0 q8 8 [] [(.r8, va 4), (.rdi, va 2), (.r9, va 5), (.rbx, va 3), (.r11, va 6), (.r12, .reg .r12), (.r10, .ptr 0 296), (.rsi, va 1), (.r13, va 11), (.r15, va 9), (.rcx, va 7), (.rax, va 10), (.rdx, va 8), (.r14, .reg .r14), (.rbp, va 0)] [] S0 = true

def W9 (l : Nat) : Prop := ∃ S0, run code jtT [3147, 3359] (q9 l).i (q9 l).S = some [⟨[], S0, .at (if l = 2 then 3359 else 3147)⟩] ∧
  lfOk [] 0 (q9 l) 8 [(0, 1400 + 96 * l, 1496 + 96 * l)] [(.rdx, .lit (l + 1)), (.r10, .reg .r10), (.rsi, .reg .rsi)] ((List.range 12).map fun i ↦ (1392 + 96 * l + 8 * i, va (if i = 9 then 9 else if i = 10 then 11 else if i = 11 then 10 else i))) S0 = true

end

public section

theorem w7_ok : W7 := ⟨_, _, y7, by decide +kernel, by decide +kernel⟩
theorem w8_ok : W8 := ⟨_, y8, by decide +kernel⟩
theorem w9_ok : ∀ l < 3, W9 l
  | 0, _ => ⟨_, y9_0, by decide +kernel⟩
  | 1, _ => ⟨_, y9_1, by decide +kernel⟩
  | 2, _ => ⟨_, y9_2, by decide +kernel⟩

section
variable [Host] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' σ'' : RtState} {lines : Nat → BitVec 64 × Nat} {O : Nat → BitVec 64 × Nat} {s0 st : MachineState} {k l j i : Nat} {b : BitVec 64 × Nat}
  {rs : List (Nat × Nat)} {m m' : MachineData}



/-- **All ranges are found**: two or more are to be sorted. -/
theorem found_step (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (h : AtFound k c F B V G ts s sp lines O l b st) (hl : l < 3) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (AtSort k c F B V G ts s sp lines O l b st' ∨ AtSorted k c F B V G ts s sp lines O l b st') ∧ Reaches s0 st') st := by
  obtain ⟨hR, hpc, r1⟩ := h
  obtain ⟨σ', h⟩ := hR.tr
  obtain ⟨S0, S1, hw, n1, n2⟩ := w7_ok
  obtain ⟨n, hl0⟩ : ∃ n, (acc c.a s l (lbsOf c.a s).length).length = n := ⟨_, rfl⟩
  have hcap := hR.cap
  have hlen := hR.len
  have wl := hR.wLen
  rw [hl0] at wl hlen
  let vs : List (BitVec 64) := [N b.2, b.1, N n]
  have tst : ∀ {r}, (!CmpOp.ult.apply .W64 (N n) (BitVec.ofNat 64 2)) = r → r = !decide (n < 2) := fun {r} h ↦ by
    rw [← h, ult_dec (x := N n) (y := BitVec.ofNat 64 2) rfl, ofNat_nat (by omega)]; rfl
  refine tm_walk hE h.body hS hp [] [] vs hw hpc rfl rfl (Nat.zero_le _) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl1 hr1 hk1 ↦ .done _ ⟨.inl ?_, hr.trans hr1⟩, fun st1 hl1 hr1 hk1 ↦ .done _ ⟨.inr ?_, hr.trans hr1⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨rfl, fw_in hR.wCap (ofNat_nat (by omega))⟩
    · exact ⟨rfl, fw_in hR.wPtr rfl⟩
    · exact ⟨rfl, fw_in wl (ofNat_nat (by omega))⟩
  · obtain ⟨K, ⟨g1, g2, -⟩, ⟨u1, -⟩⟩ := lf_out (rw := []) (rr := []) (vs := vs) hl1 hk1 n1
    have hst : Stay c [(16, 24)] (psRegion c :: (ownT c F B V G ts s O l ++ vb 16 b)) st.data st1.data := K.stay0 hE h.body (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
    have e : ¬ n < 2 := by simpa using (tst hl1.2.1.1).symm
    exact ⟨hR.keep hE hl K.body hst rfl rfl, by rw [hl0]; omega, hl1.2.2, g1, g2.trans r1, u1⟩
  · obtain ⟨K, ⟨g1, g2, -⟩, ⟨u1, -⟩⟩ := lf_out (rw := []) (rr := []) (vs := vs) hl1 hk1 n2
    have hst : Stay c [(16, 24)] (psRegion c :: (ownT c F B V G ts s O l ++ vb 16 b)) st.data st1.data := K.stay0 hE h.body (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
    have e : n < 2 := by simpa using (tst hl1.2.1.1).symm
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (show (acc c.a s l (lbsOf c.a s).length).length = 1 by rw [hl0]; omega)
    have eo : onesM c.a s l = acc c.a s l (lbsOf c.a s).length := by rw [ones_eq, hx]; exact List.mergeSort_singleton _
    exact ⟨eo ▸ hR.keep hE hl K.body hst rfl rfl, hl1.2.2, g1, g2.trans r1, u1⟩

/-- **The side's registers come back.** -/
theorem sorted_step (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (h : AtSorted k c F B V G ts s sp lines O l b st) (hl : l < 3) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtEnd k c F B V G ts s sp lines O l b st' ∧ Reaches s0 st') st := by
  obtain ⟨hR, hpc, r1, r2, w16⟩ := h
  obtain ⟨σ', h⟩ := hR.tr
  obtain ⟨S0, hw, n1⟩ := w8_ok
  obtain ⟨n, hl0⟩ : ∃ n, (onesM c.a s l).length = n := ⟨_, rfl⟩
  have hcap := hR.cap
  have hlen := hR.len
  have wl := hR.wLen
  rw [hl0] at wl hlen
  obtain ⟨hn, -⟩ := h.num
  obtain ⟨c1, d1⟩ := h.cap_lt (k := 0) (by decide) hl
  obtain ⟨c2, d2⟩ := h.cap_lt (k := 1) (by decide) hl
  obtain ⟨c3, d3⟩ := h.cap_lt (k := 2) (by decide) hl
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, -⟩ := hR.sav
  let vs : List (BitVec 64) := [N n, N (88 * (lbsOf c.a s).length), V 0 l, V 1 l, N (capT c s 0 l), N (capT c s 1 l), N (capT c s 2 l), V 2 l, N (l + 1), N (sizT c s 1 l), N (sizT c s 2 l), N (sizT c s 0 l)]
  refine tm_walk hE h.body hS hp [] [] vs hw hpc rfl rfl (Nat.zero_le _) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial⟩ ⟨fun st1 hl1 hr1 hk1 ↦ .done _ ⟨?_, hr.trans hr1⟩, trivial⟩
  · simp only [List.mem_cons, savedW, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, fw_in wl (ofNat_nat (by omega))⟩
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
  · obtain ⟨K, ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, -⟩, -⟩ := lf_out (rw := []) (rr := []) (vs := vs) hl1 hk1 n1
    have hst : Stay c [] (psRegion c :: (ownT c F B V G ts s O l ++ vb 16 b)) st.data st1.data := K.stay0 hE h.body (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
    have hR1 := hR.keep hE hl K.body hst rfl rfl
    exact ⟨hR1.tr, hl1.2.2, hR.len.2, by omega, hR.ptr, hR1.ranges, ⟨g1, g2, g3, g4, g5, g6.trans r2, g7, g8, g9, g10, g11, g12, g13, g14.trans r1, trivial⟩, by rw [hl0]; exact g15, hst.fw w16 rfl (by omega)⟩

omit [Host] in
theorem putO_self : putO O l b l = b := ite_eq_left rfl
omit [Host] in
theorem putO_lt (h : i < l) : putO O l b i = O i := ite_eq_right (by omega)

omit [Host] in
theorem blT_put : blT c B V G ts s (putO O l b) (l + 1) = blT c B V G ts s O l ++ vb 16 b := by
  unfold blT
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, putO_self, ← List.append_assoc]
  congr 2
  exact List.flatMap_congr fun i hi ↦ by rw [putO_lt (List.mem_range.mp hi)]

/-- **The side's tree is made.** -/
theorem tree_step (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (h : AtEnd k c F B V G ts s sp lines O l b st) (hl : l < 3) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtHd k c F B V G ts s sp lines (putO O l b) (l + 1) st' ∧ Reaches s0 st') st := by
  obtain ⟨⟨σ', h⟩, hpc, hlen, hcap, hptr, hrs, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, -⟩, r15, w16⟩ := h
  obtain ⟨S0, hw, n1⟩ := w9_ok l hl
  obtain ⟨n, hl0⟩ : ∃ n, (onesM c.a s l).length = n := ⟨_, rfl⟩
  rw [hl0] at hlen r15
  obtain ⟨c1, d1⟩ := h.cap_lt (k := 0) (by decide) hl
  obtain ⟨c2, d2⟩ := h.cap_lt (k := 1) (by decide) hl
  obtain ⟨c3, d3⟩ := h.cap_lt (k := 2) (by decide) hl
  let vs : List (BitVec 64) := [N (capT c s 0 l), V 0 l, N (sizT c s 0 l), N (capT c s 1 l), V 1 l, N (sizT c s 1 l), N (capT c s 2 l), V 2 l, N (sizT c s 2 l), N b.2, N n, b.1]
  refine tm_walk hE h.body hS hp [] [] vs hw hpc rfl rfl (Nat.zero_le _) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial⟩ ⟨fun st1 hl1 hr1 hk1 ↦ .done _ ⟨?_, hr.trans hr1⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact r6
    · exact r1
    · exact r2
    · exact r9
    · exact r3
    · exact r4
    · exact r10
    · exact r5
    · exact r11
    · exact r12
    · exact r14
    · exact r15
    · exact r13
  · obtain rfl := List.mem_singleton.mp hy
    exact ⟨rfl, fw_in w16 rfl⟩
  · obtain ⟨K, ⟨g1, g2, g3, -⟩, hws⟩ := lf_out (rw := []) (rr := []) (vs := vs) hl1 hk1 n1
    have hst : Stay c [(1392 + 96 * l, 1488 + 96 * l)] (psRegion c :: (ownT c F B V G ts s O l ++ vb 16 b)) st.data st1.data := K.stay0 hE h.body (fun y hy ↦ List.mem_cons.mp hy) rfl (by interval_cases l <;> decide)
    have rd : ∀ {y}, y ∈ ownT c F B V G ts s O l → y ∈ psRegion c :: (ownT c F B V G ts s O l ++ vb 16 b) := fun h ↦ List.mem_cons_of_mem _ (List.mem_append_left _ h)
    have cl : ∀ o, o + 8 ≤ 1392 + 96 * l ∨ 1488 + 96 * l ≤ o → clear [(1392 + 96 * l, 1488 + 96 * l)] o = true := fun o h ↦ by
      simp only [clear, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, Nat.ble_eq]
      omega
    have fw : ∀ {o v}, FW c st.data o v → o + 8 ≤ 1392 + 96 * l ∨ 1488 + 96 * l ≤ o → o + 8 ≤ 2528 → FW c st1.data o v := fun h h1 ho ↦ hst.fw h (cl _ h1) ho
    have hw12 : ∀ i < 12, FW c st1.data (1392 + 96 * l + 8 * i) (vs.getD (if i = 9 then 9 else if i = 10 then 11 else if i = 11 then 10 else i) 0).toNat := fun i hi ↦ by
      have := mem_of_allOf hws (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      interval_cases i <;> exact this
    have hbd : Body c σ' lines (c.a.ps.heap.blocks ++ F.blocks c.a ++ blT c B V G ts s (putO O l b) (l + 1)) 0 st1.data := by rw [blT_put, own_app]; exact K.body
    have hclr : leavesClear [(1392 + 96 * l, 1488 + 96 * l)] = true := by interval_cases l <;> decide
    have hclr' : (words0Clear [(1392 + 96 * l, 1488 + 96 * l)] && wordsPClear [(1392 + 96 * l, 1488 + 96 * l)] && sidesClear [(1392 + 96 * l, 1488 + 96 * l)]) = true := by interval_cases l <;> decide
    have tr : Tr c F B V G ts s sp (putO O l b) (l + 1) [] σ' lines st1.data := by
      refine ⟨base_keep hE h.base (by rw [List.append_nil]; exact hbd) hst hclr' List.mem_cons_self fun y hy ↦ rd (heap_ownT hy), blocksOk_keep hE h.body K.body h.blocks hst hclr fun y hy ↦ rd (B_ownT hy),
        groupsOk_keep h.groups hst hclr fun y hy ↦ rd (G_ownT hy), tasksOk_keep h.tasks hst hclr fun y hy ↦ rd (ts_ownT hy), fw h.nBlocks (by omega) (by omega), fw h.stop (by omega) (by omega), fw h.bytes (by omega) (by omega), fw h.first (by omega) (by omega),
        fun n hn i hi ↦ ?_, fun n hn i hi ↦ slotsAt_keep (h.slots n hn i hi) (hst.held (.inr ⟨_, rd (lev_ownT hn hi), rfl, Nat.mul_le_mul_left _ siz_capT⟩)), h.ptrs, fun i hi ↦ ?_, fun i hi ↦ ?_, ⟨fw h.ends.1 (by omega) (by omega), fw h.ends.2.1 (by omega) (by omega), fw h.ends.2.2 (by omega) (by omega)⟩⟩
      · obtain ⟨g1, g2, g3⟩ := h.iters n hn i hi
        have ho : itOff n ≤ 480 := by unfold itOff; split <;> omega
        exact ⟨fw g1 (by omega) (by omega), fw g2 (by omega) (by omega), fw g3 (by omega) (by omega)⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · rw [putO_lt hi]
          obtain ⟨⟨g1, g2⟩, g3⟩ := h.ones i hi
          exact ⟨⟨g1, rangesAt_keep g2 (hst.held (held_vb (fun x hx ↦ rd (O_ownT hi hx)) g1))⟩, g3⟩
        · rw [putO_self]
          have hlen' : (onesM c.a s i).length ≤ b.2 := by rw [hl0]; exact hlen
          exact ⟨⟨hlen', rangesAt_keep hrs (hst.held (held_vb (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx)) hlen'))⟩, hcap, hptr⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · unfold TreeW
          rw [putO_lt hi]
          obtain ⟨g1, g2, g3, g4⟩ := h.done i hi
          refine ⟨fun n hn ↦ ?_, fw g2 (by omega) (by omega), fw g3 (by omega) (by omega), fw g4 (by omega) (by omega)⟩
          obtain ⟨g5, g6, g7⟩ := g1 n hn
          exact ⟨fw g5 (by omega) (by omega), fw g6 (by omega) (by omega), fw g7 (by omega) (by omega)⟩
        · unfold TreeW
          rw [putO_self, hl0]
          have v : ∀ {a a' o w}, FW c st1.data a o → a = a' → o = w → FW c st1.data a' w := fun h e1 e2 ↦ e1 ▸ e2 ▸ h
          refine ⟨fun n hn ↦ ?_, v (hw12 9 (by decide)) (by omega) (ofNat_nat (by omega)), v (hw12 10 (by decide)) (by omega) rfl, v (hw12 11 (by decide)) (by omega) (ofNat_nat (by omega))⟩
          interval_cases n
          · exact ⟨v (hw12 0 (by decide)) (by omega) (ofNat_nat (by omega)), v (hw12 1 (by decide)) (by omega) rfl, v (hw12 2 (by decide)) (by omega) (ofNat_nat (by omega))⟩
          · exact ⟨v (hw12 3 (by decide)) (by omega) (ofNat_nat (by omega)), v (hw12 4 (by decide)) (by omega) rfl, v (hw12 5 (by decide)) (by omega) (ofNat_nat (by omega))⟩
          · exact ⟨v (hw12 6 (by decide)) (by omega) (ofNat_nat (by omega)), v (hw12 7 (by decide)) (by omega) rfl, v (hw12 8 (by decide)) (by omega) (ofNat_nat (by omega))⟩
    refine ⟨⟨σ', tr⟩, ?_⟩
    have hpc1 := hl1.2.2
    rcases (show l < 2 ∨ l = 2 by omega) with h2 | rfl
    · rw [ite_eq_right (show ¬ l = 2 by omega)] at hpc1
      exact .inl ⟨by omega, hpc1, g1, g2.trans r7, g3.trans r8⟩
    · exact .inr ⟨rfl, hpc1⟩

end

#guard_axioms found_step
#guard_axioms sorted_step
#guard_axioms tree_step

end

end ProverAsm.Bus.X64.Balance.Trees
