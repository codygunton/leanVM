module

public import ProverAsm.Bus.X64.Balance.Serial.Sides
import ProverAsm.Bus.X64.Balance.Leaves.Stretch
import all ProverAsm.Bus.X64.Balance.Serial.Cuts
import ProverAsm.Heavy

/-!
# The serial pass of `prove_balance` (x86-64)

`to_leaves`: from the cut after the dispatch (directive 2588, `AtFilled`) each run comes to the cut with every leaf and every product (directive 3089, `AtLeaves`), or to a refused allocation of a callee that the code names.
-/

namespace ProverAsm.Bus.X64.Balance.Serial

open LeanVM.Parameters LeanVM.Prover
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Model.Bus.Leaves (Levels writeAt size_writeAt getElem?_writeAt getElem?_writeAt_hi)
open ProverAsm.Model.Bus.Stages (BusState)
open ProverAsm.Bus.X64.Balance.Decompose (sideBlks)
open LeanVM.Protocol.Compile (Sponge)
open ProverAsm.Contract.Bus.Callees (FillSpec SlotsAt)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

/-! ## The walks -/

@[expose] public section

/-- What the pass's start writes in the frame. -/
def startL : List (Nat × Nat) := [(32, 40), (64, 72), (96, 120), (144, 176), (224, 240)]

def W0 : Prop := ∃ S, run code jtS [2624] p0.i p0.S = some [⟨[], S, .at 2624⟩] ∧ writesWithin S [(0, 40, 48), (0, 72, 80), (0, 104, 128), (0, 152, 184), (0, 232, 248)] = true ∧ S.reg .rsp = some (.ptr 0 (8 : Nat)) ∧
  S.reg .rbp = some (.lit 0) ∧ S.reg .r15 = some (.lit 0) ∧ S.reg .rcx = some (.bin .add .W64 (va 0) (.bin .mul .W64 (va 1) (.lit 88))) ∧ hasWord p0 S 0 (32 + 8) (va 1) = true ∧
  hasWord p0 S 0 (64 + 8) (.bin .add .W64 (va 0) (.bin .mul .W64 (va 1) (.lit 88))) = true ∧ hasWord p0 S 0 (224 + 8) (.bin .mul .W64 (va 1) (.lit 88)) = true ∧ hasWord p0 S 0 (232 + 8) (va 0) = true ∧ hasWord p0 S 0 (160 + 8) (.lit 1) = true ∧ hasWord p0 S 0 (168 + 8) (.lit 0) = true

def W1 (l : Nat) : Prop := ∃ S0 S1, run code jtS [2636, 2670] (p1 l).i (p1 l).S = some [⟨[(.cmp .eq .W64 (va 3) (.lit 0), true)], S0, .at 2670⟩, ⟨[(.cmp .eq .W64 (va 3) (.lit 0), false)], S1, .at 2636⟩] ∧
  (∀ S ∈ [S0, S1], writesWithin S [] = true ∧ S.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ S.reg .rcx = some (va 0) ∧ S.reg .rbp = some (.lit l) ∧ S.reg .r9 = some (va 1) ∧ S.reg .r15 = some (.lit (24 * l))) ∧ S1.reg .rbx = some (va 2)

def cE : SBool := .not (.cmp .eq .W64 (va 0) (.lit 0))
def cL : SBool := .cmp .eq .W64 (.bin .and .W64 (va 1) (va 1)) (.lit 0)

def W4 (l : Nat) : Prop := ∃ S0 S1 S2, run code jtS [2682, 4557] (p4 l).i (p4 l).S = some [⟨[(cE, true)], S0, .at 2682⟩, ⟨[(cL, true), (cE, false)], S1, .at 4557⟩, ⟨[(cL, false), (cE, false)], S2, .at 2682⟩] ∧
  (∀ S ∈ [S0, S2], S.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ S.reg .rsi = some (va 1) ∧ S.reg .rbp = some (.lit l) ∧ S.reg .r15 = some (.lit (24 * l)) ∧ S.reg .r9 = some (.reg .r9)) ∧ writesWithin S0 [] = true ∧ writesWithin S2 [(1, 0, 24)] = true ∧
  hasWord (p4 l) S2 1 (8 * 0) (.lit 1) = true ∧ hasWord (p4 l) S2 1 (8 * 1) (.lit 0) = true ∧ hasWord (p4 l) S2 1 (8 * 2) (.lit 0) = true

def cEnd : SBool := .cmp .eq .W64 (.bin .add .W64 (.lit 24) (va 1)) (.lit 72)

def W9 : Prop := ∃ S, run code jtS [2624, 3089] p9.i p9.S = some [⟨[(cEnd, true)], S, .at 3089⟩, ⟨[(cEnd, false)], S, .at 2624⟩] ∧ writesWithin S [] = true ∧ S.reg .rsp = some (.ptr 0 (8 : Nat)) ∧
  S.reg .rbp = some (.bin .add .W64 (va 0) (.lit 1)) ∧ S.reg .r15 = some (.bin .add .W64 (.lit 24) (va 1)) ∧ S.reg .rcx = some (.reg .rcx)

/-- The levels with the sides below `l` done. -/
def doneL (a : BalanceArgs) (s : BusState) (l : Nat) : Levels :=
  ⟨fun i ↦ if i < l then valsM a s i else (levels1 a s).values i, fun i ↦ if i < l then foursM a s i else (levels1 a s).fours i, fun i ↦ if i < l then sixteensM a s i else (levels1 a s).sixteens i⟩

end

public section

set_option Elab.async false in
theorem w0_ok : W0 := ⟨_, w0, by decide +kernel⟩

set_option Elab.async false in
theorem w1_all : ∀ l < 3, W1 l
  | 0, _ => ⟨_, _, w1_0, by decide +kernel⟩
  | 1, _ => ⟨_, _, w1_1, by decide +kernel⟩
  | 2, _ => ⟨_, _, w1_2, by decide +kernel⟩

set_option Elab.async false in
theorem w4_all : ∀ l < 3, W4 l
  | 0, _ => ⟨_, _, _, w4_0, by decide +kernel⟩
  | 1, _ => ⟨_, _, _, w4_1, by decide +kernel⟩
  | 2, _ => ⟨_, _, _, w4_2, by decide +kernel⟩

theorem w9_ok : W9 := ⟨_, w9, by decide +kernel⟩

/-! ## The levels between the sides -/

theorem doneL_zero (a : BalanceArgs) (s : BusState) : doneL a s 0 = levels1 a s := by simp [doneL]

theorem doneL_succ (a : BalanceArgs) (s : BusState) (l : Nat) : put (put (put (doneL a s l) 0 l (valsM a s l)) 1 l (foursM a s l)) 2 l (sixteensM a s l) = doneL a s (l + 1) := by
  unfold put doneL
  congr 1 <;> funext i <;> rcases Nat.lt_trichotomy i l with h | rfl | h
  all_goals first
    | (simp [h, Nat.le_of_lt h, Nat.ne_of_lt h]; done)
    | simp [show ¬ i < l by omega, show ¬ i ≤ l by omega, show ¬ i = l by omega]
    | simp

theorem doneL_three (a : BalanceArgs) (s : BusState) {k l : Nat} (hl : l < 3) : levelAt (doneL a s 3) k l = levelAt (levels2 a s) k l := by
  rcases k with _ | _ | k
  · exact (ite_eq_left hl).trans (tree_vals a s l).symm
  · exact (ite_eq_left hl).trans (tree_fours a s l).symm
  · exact (ite_eq_left hl).trans (tree_sixteens a s l).symm

theorem doneL_self (a : BalanceArgs) (s : BusState) (k l : Nat) : levelAt (doneL a s l) k l = levelAt (levels1 a s) k l := by
  rcases k with _ | _ | k <;> exact ite_eq_right (Nat.lt_irrefl l)

/-- One slot's write, as the model's `set!`. -/
theorem writeAt_one {x : Array (Option E)} {v : E} (h : 0 < x.size) : writeAt x 0 (([v] : List E).map some).toArray = x.set! 0 (some v) := by
  apply Array.ext_getElem?
  intro i
  rw [getElem?_writeAt, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  rcases i with _ | i
  · simp [h]
  · simp

theorem ones_bytes {d : DataMem} {p : BitVec 64} (h0 : ProverAsm.Runtime.WordAt d (p + BitVec.ofNat 64 (8 * 0)) 8 1) (h1 : ProverAsm.Runtime.WordAt d (p + BitVec.ofNat 64 (8 * 1)) 8 0) (h2 : ProverAsm.Runtime.WordAt d (p + BitVec.ofNat 64 (8 * 2)) 8 0) :
    BytesAt d p (1 : E).toBytes := by
  have key : ∀ k (hk : k < 3), ProverAsm.Runtime.WordAt d (p + BitVec.ofNat 64 (8 * k)) 8 (ProverAsm.Bus.X64.ProductsInto.limbW (1 : E) ⟨k, hk⟩).toNat
    | 0, _ => by rw [show (ProverAsm.Bus.X64.ProductsInto.limbW (1 : E) ⟨0, by decide⟩).toNat = 1 by decide +kernel]; exact h0
    | 1, _ => by rw [show (ProverAsm.Bus.X64.ProductsInto.limbW (1 : E) ⟨1, by decide⟩).toNat = 0 by decide +kernel]; exact h1
    | 2, _ => by rw [show (ProverAsm.Bus.X64.ProductsInto.limbW (1 : E) ⟨2, by decide⟩).toNat = 0 by decide +kernel]; exact h2
  refine ProverAsm.Bus.X64.ProductsInto.bytesAt_of_limbs fun k hk t ht ↦ ?_
  have := ProverAsm.Bus.X64.LayoutOf.Body.byte_of_wordAt (key k hk) ht
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this

section
variable [Host] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {v : Levels} {st s0 : MachineState} {k l Sr : Nat}

/-- **The state between the sides** (directive 2624), or after the last one (3089). -/
@[expose] def AtSd (k : Nat) (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (l : Nat) (st : MachineState) : Prop :=
  (∃ σ', Pass c F B V G ts s sp σ' lines (doneL c.a s l) st.data) ∧ ((st.pc = Host.addrOf (k + 2624) ∧ l < 3 ∧ reg st.data .rbp = BitVec.ofNat 64 l ∧ reg st.data .r15 = BitVec.ofNat 64 (24 * l) ∧ reg st.data .rcx = off B.buf.1 (88 * (lbsOf c.a s).length)) ∨
    (st.pc = Host.addrOf (k + 3089) ∧ l = 3))

omit [Host] in
/-- A region that the body holds is the `ProverState` or a block. -/
theorem hall {bs : List (BitVec 64 × Nat)} : ∀ y ∈ psRegion c :: bs, y = psRegion c ∨ y ∈ bs := fun _ hy ↦ List.mem_cons.mp hy

/-- **The start**: the pass's own words. -/
theorem pass_start (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (hpc : st.pc = Host.addrOf (k + 2588)) (h : AtFilled c F B V G ts s sp σ' lines st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ AtSd k c F B V G ts s sp lines 0 st' ∧ Reaches st st') st := by
  obtain ⟨S, hw, a1, a2, a3, a4, a5, w1, w2, w3, w4, w5, w6⟩ := w0_ok
  have b := h.base.body
  obtain ⟨⟨⟨cp, -, e1, e2, -⟩, -⟩, hnw, -⟩ := h.blocks.blocks
  have hle : (lbsOf c.a s).length ≤ B.buf.2 := h.blocks.blocks.1.le
  rw [bf_off] at e1 e2
  have e1 := ProverAsm.Bus.X64.wordAt_of_usizeAt e1
  have e2 := ProverAsm.Bus.X64.wordAt_of_usizeAt e2
  have hnw : B.buf.1.toNat + 88 * B.buf.2 ≤ 2 ^ 64 := hnw
  have hn : (lbsOf c.a s).length < 2 ^ 64 := by omega
  let vs : List (BitVec 64) := [B.buf.1, BitVec.ofNat 64 (lbsOf c.a s).length]
  refine tm_walk hE b hS hp [] [] vs hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun _ h ↦ absurd h List.not_mem_nil) List.Pairwise.nil (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun w hw' ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun q hq ↦ ?_) ⟨trivial, trivial⟩ ⟨fun st1 hl1 hr1 hk1 ↦ .done _ ⟨⟨⟨σ', ?_⟩, .inl ⟨hl1.2.2, by decide, hl1.1.regs _ _ a3, hl1.1.regs _ _ a4, ?_⟩⟩, hr1⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨rfl, fw_in e1 rfl⟩
    · exact ⟨rfl, fw_in e2 (ofNat_nat hn)⟩
  · obtain rfl := List.mem_singleton.mp hq
    exact mask_lt (frame_aligned hE hS)
  · rw [doneL_zero]
    have K := hk1 (o := 8) (δ' := 0) _ a2 rfl a1 rfl
    have hs : Stay c startL (psRegion c :: ownS c F B V G ts s) st.data st1.data := K.stay0 hE b hall rfl (by decide)
    have rd : ∀ {y}, y ∈ ownS c F B V G ts s → y ∈ psRegion c :: ownS c F B V G ts s := List.mem_cons_of_mem _
    have v88 : ((Sym.bin .mul .W64 (va 1) (.lit 88)).eval ((p0).envAt k (gh c.m0 ([] ++ []) vs) st.data)).toNat = 88 * (lbsOf c.a s).length := by
      show (BitVec.ofNat 64 (lbsOf c.a s).length * BitVec.ofNat 64 88).toNat = _
      rw [BitVec.toNat_mul, ofNat_nat hn, show (BitVec.ofNat 64 88).toNat = 88 from rfl]
      have e : (2 : Nat) ^ Width.W64.bits = 2 ^ 64 := rfl
      rw [e]
      omega
    have vend : (Sym.bin .add .W64 (va 0) (.bin .mul .W64 (va 1) (.lit 88))).eval ((p0).envAt k (gh c.m0 ([] ++ []) vs) st.data) = off B.buf.1 (88 * (lbsOf c.a s).length) := by
      show B.buf.1 + (Sym.bin .mul .W64 (va 1) (.lit 88)).eval ((p0).envAt k (gh c.m0 ([] ++ []) vs) st.data) = B.buf.1 + BitVec.ofNat 64 _
      rw [← v88, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine ⟨base_keep hE h.base K.body hs (by decide) List.mem_cons_self fun b hb ↦ rd (List.mem_append_left _ hb), blocksOk_keep hE b K.body h.blocks hs (by decide) fun b hb ↦ rd (B_own hb), fun k' hk' l' hl' ↦ ?_, fun _ _ _ _ ↦ rfl,
      groupsOk_keep h.groups hs (by decide) fun b hb ↦ rd (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hb))), tasksOk_keep h.tasks hs (by decide) fun b hb ↦ rd (List.mem_append_right _ (List.mem_append_right _ hb)),
      leaf_fw rfl (Nat.le_of_ble_eq_true rfl) hl1 w1 (ofNat_nat hn), leaf_fw rfl (Nat.le_of_ble_eq_true rfl) hl1 w2 (congrArg BitVec.toNat vend), leaf_fw rfl (Nat.le_of_ble_eq_true rfl) hl1 w3 v88, leaf_fw rfl (Nat.le_of_ble_eq_true rfl) hl1 w4 rfl,
      leaf_fw rfl (Nat.le_of_ble_eq_true rfl) hl1 w5 rfl, leaf_fw rfl (Nat.le_of_ble_eq_true rfl) hl1 w6 rfl⟩
    obtain ⟨g1, g2⟩ := h.levels k' hk' l' hl'
    have ho : 736 ≤ levOff k' ∧ levOff k' ≤ 976 := by unfold levOff; split <;> omega
    refine ⟨g1.keep (hs.eqs (o := levOff k' + 24 * l') (n := 24) ?_ (by omega)), slotsAt_keep g2 (hs.held (.inr ⟨levB c V s k' l', rd (levB_own hk' hl'), rfl, Nat.mul_le_mul_left _ size_cap⟩))⟩
    simp only [clear, startL, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
    omega
  · refine (hl1.1.regs _ _ a5).trans ?_
    show B.buf.1 + BitVec.ofNat 64 (lbsOf c.a s).length * BitVec.ofNat 64 88 = B.buf.1 + BitVec.ofNat 64 _
    rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- **A side's start**: the side's first `LeafBlock`. -/
theorem side_start (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (hl : l < 3) (h : AtSd k c F B V G ts s sp lines l st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtBlk k c F B V G ts s sp lines (doneL c.a s l) l 0 st' ∧ Reaches st st') st := by
  obtain ⟨⟨σ', h⟩, ⟨hpc, -, hbp, h15, hcx⟩ | ⟨-, he⟩⟩ := h
  swap
  · omega
  obtain ⟨S0, S1, hw, hS01, e1⟩ := w1_all l hl
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hS01 S0 (by simp)
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hS01 S1 (by simp)
  have b := h.base.body
  have hlen := h.blocks.lens l hl
  have hN : lenOf c.a s l < 2 ^ 64 := by have := hlen.2 ▸ wordOf_lt_pow _ _ 8; exact this
  have hn : (lbsOf c.a s).length < 2 ^ 64 := by have := h.nBlocks.2 ▸ wordOf_lt_pow _ _ 8; exact this
  have self : put (doneL c.a s l) 0 l (small c.a s l 0).1 = doneL c.a s l := by
    rw [small_zero, show (levels1 c.a s).values l = levelAt (doneL c.a s l) 0 l from (doneL_self c.a s 0 l).symm]
    exact put_self (by decide)
  have n0 : ∀ {b : Bool}, CmpOp.eq.apply .W64 (BitVec.ofNat 64 (lbsOf c.a s).length) (BitVec.ofNat 64 0) = b → (b = true ↔ (lbsOf c.a s).length = 0) := fun hc ↦ by
    rw [eq_dec hc, decide_eq_true_iff, ← BitVec.toNat_inj, ofNat_nat hn]
    rfl
  let vs : List (BitVec 64) := [reg st.data .rcx, BitVec.ofNat 64 (lenOf c.a s l), B.buf.1, BitVec.ofNat 64 (lbsOf c.a s).length]
  refine tm_walk hE b hS hp [] [] vs hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun _ h ↦ absurd h List.not_mem_nil) List.Pairwise.nil (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl1 hr1 hk1 ↦ .done _ ?_, fun st1 hl1 hr1 hk1 ↦ .done _ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact hbp
    · exact h15
    · rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · exact ⟨rfl, fw_in hlen (ofNat_nat hN)⟩
    · exact ⟨rfl, fw_in h.first rfl⟩
    · exact ⟨rfl, fw_in h.nBlocks (ofNat_nat hn)⟩
  · have K := hk1 (o := 8) (δ' := 0) [] a2 rfl a1 rfl
    refine ⟨⟨⟨σ', by rw [self]; exact h.keep hE K.body (K.stay0 hE b hall rfl rfl)⟩, hl1.1.regs _ _ a4, hl1.1.regs _ _ a6, (congrArg BitVec.toNat (hl1.1.regs _ _ a5)).trans (ofNat_nat hN), .inr ⟨hl1.2.2, ((n0 hl1.2.1.1).mp rfl).symm⟩⟩, hr1⟩
  · have K := hk1 (o := 8) (δ' := 0) [] d2 rfl d1 rfl
    refine ⟨⟨⟨σ', by rw [self]; exact h.keep hE K.body (K.stay0 hE b hall rfl rfl)⟩, hl1.1.regs _ _ d4, hl1.1.regs _ _ d6, (congrArg BitVec.toNat (hl1.1.regs _ _ d5)).trans (ofNat_nat hN),
      .inl ⟨hl1.2.2, Nat.pos_of_ne_zero (mt (n0 hl1.2.1.1).mpr Bool.false_ne_true), ?_, (hl1.1.regs _ _ d3).trans hcx⟩⟩, hr1⟩
    rw [Nat.mul_zero]
    exact (hl1.1.regs _ _ e1).trans (BitVec.add_zero _).symm

/-- **The one leaf of a side with no block.** -/
theorem side_vals (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (hl : l < 3) (h : AtBlk k c F B V G ts s sp lines (doneL c.a s l) l (lbsOf c.a s).length st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2682) ∧ (∃ σ', Pass c F B V G ts s sp σ' lines (put (doneL c.a s l) 0 l (valsM c.a s l)) st'.data) ∧ (reg st'.data .rsi).toNat = lenOf c.a s l ∧
      (reg st'.data .r9).toNat = tailM c.a s l ∧ reg st'.data .rbp = BitVec.ofNat 64 l ∧ reg st'.data .r15 = BitVec.ofNat 64 (24 * l) ∧ Reaches st st') st := by
  obtain ⟨⟨σ', h⟩, hbp, h15, h9, ⟨-, he, -, -⟩ | ⟨hpc, -⟩⟩ := h
  · omega
  obtain ⟨S0, S1, S2, hw, hS02, c0, c2, w1, w2, w3⟩ := w4_all l hl
  obtain ⟨a2, a3, a4, a5, a6⟩ := hS02 S0 (by simp)
  obtain ⟨d2, d3, d4, d5, d6⟩ := hS02 S2 (by simp)
  have b := h.base.body
  have hcnt := h.blocks.counts l hl
  have hC : (sideBlks c.a l).length < 2 ^ 64 := by have := hcnt.2 ▸ wordOf_lt_pow _ _ 8; exact this
  obtain ⟨e1, e2⟩ := h.lev (k := 0) (by decide) hl
  rw [show (levelAt (levels1 c.a s) 0 l).size = lenOf c.a s l from values1_size c.a s l] at e2
  have hN : lenOf c.a s l < 2 ^ 64 := by have := e2.2 ▸ wordOf_lt_pow _ _ 8; exact this
  have hpos := lenOf_pos c.a s l
  have hW : levB c V s 0 l ∈ ownS c F B V G ts s := levB_own (by decide) hl
  have hcap : 24 ≤ (levB c V s 0 l).2 := by
    show 24 ≤ 24 * levCap (levels1 c.a s) 0 l
    have := size_cap (c := c) (s := s) (k := 0) (l := l)
    rw [show (levelAt (levels1 c.a s) 0 l).size = lenOf c.a s l from values1_size c.a s l] at this
    omega
  have hr : OwnPart (ownS c F B V G ts s) (V 0 l, 24) := ⟨_, hW, 0, (BitVec.add_zero _).symm, by omega, Nat.zero_lt_succ _⟩
  have hone := const_at hE b one_sub
  have hmem : (addrOf ProverAsm.Contract.Bus.BalanceCallees.oneLabel, 24) ∈ roRs := by
    have := const_region one_sub
    rwa [show (1 : E).toBytes.length = 24 from eBytes_length 1] at this
  have nE : ∀ {b : Bool}, (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (sideBlks c.a l).length) (BitVec.ofNat 64 0)) = b → (b = true ↔ (sideBlks c.a l).length ≠ 0) := fun {b} hc ↦ by
    rw [← hc, Bool.not_eq_true', eq_dec (x := BitVec.ofNat 64 (sideBlks c.a l).length) (y := BitVec.ofNat 64 0) rfl, decide_eq_false_iff_not, ← BitVec.toNat_inj, ofNat_nat hC]
    rfl
  let vs : List (BitVec 64) := [BitVec.ofNat 64 (sideBlks c.a l).length, BitVec.ofNat 64 (lenOf c.a s l)]
  refine tm_walk hE b hS hp [(V 0 l, 24)] [(addrOf ProverAsm.Contract.Bus.BalanceCallees.oneLabel, 24)] vs hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun r hr' ↦ List.mem_singleton.mp hr' ▸ hr) (List.pairwise_singleton _ _)
    (fun r hr' ↦ List.mem_singleton.mp hr' ▸ ⟨hmem, Nat.zero_lt_succ _⟩) (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl1 hr1 hk1 ↦ .done _ ?_, fun st1 hl1 hr1 hk1 ↦ ?_, fun st1 hl1 hr1 hk1 ↦ .done _ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact hbp
    · exact h15
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, fw_in hcnt (ofNat_nat hC)⟩
    · refine ⟨rfl, fw_in (v := lenOf c.a s l) ?_ (ofNat_nat hN)⟩
      rw [show 912 + 24 * l = levOff 0 + 24 * l + 16 by show _ = 896 + _ + _; omega]
      exact e2
    · refine ⟨rfl, fw_in (v := (V 0 l).toNat) ?_ (congrArg BitVec.toNat (BitVec.add_zero _))⟩
      rw [show 904 + 24 * l = levOff 0 + 24 * l + 8 by show _ = 896 + _ + _; omega]
      exact e1
    · exact ⟨rfl, bytes_word (o := 0) (v := 1) hone (by decide) (by decide +kernel)⟩
    · exact ⟨rfl, bytes_word (o := 8) (v := 0) hone (by decide) (by decide +kernel)⟩
  · obtain rfl := List.mem_singleton.mp hp'
    rfl
  · have K := hk1 (o := 8) (δ' := 0) [] a2 rfl c0 rfl
    have hv : valsM c.a s l = (small c.a s l (lbsOf c.a s).length).1 := by
      unfold valsM
      rw [side_empty c.a s l hl, decide_eq_false ((nE hl1.2.1.1).mp rfl)]
      rfl
    rw [hv]
    exact ⟨hl1.2.2, ⟨σ', h.keep hE K.body (K.stay0 hE b hall rfl rfl)⟩, (congrArg BitVec.toNat (hl1.1.regs _ _ a3)).trans (ofNat_nat hN), (congrArg BitVec.toNat (hl1.1.regs _ _ a6)).trans h9, hl1.1.regs _ _ a4, hl1.1.regs _ _ a5, hr1⟩
  · have h0 := of_decide_eq_true ((eq_dec (x := BinOp.apply .and .W64 (BitVec.ofNat 64 (lenOf c.a s l)) (BitVec.ofNat 64 (lenOf c.a s l))) hl1.2.1.1).symm)
    have h0 := congrArg BitVec.toNat h0
    simp only [BinOp.apply, ext_W64, low_W64, BitVec.and_self, ofNat_nat hN] at h0
    exact absurd h0 (Nat.ne_of_gt hpos)
  · have K := hk1 (o := 8) (δ' := 0) _ d2 rfl c2 rfl
    have hv : valsM c.a s l = writeAt (levelAt (put (doneL c.a s l) 0 l (small c.a s l (lbsOf c.a s).length).1) 0 l) 0 (([1] : List E).map some).toArray := by
      rw [levelAt_put (by decide) (by decide), ite_eq_left ⟨rfl, rfl⟩, writeAt_one (by rw [small_size]; exact hpos)]
      unfold valsM
      rw [side_empty c.a s l hl, decide_eq_true (not_not.mp (mt (nE hl1.2.1.2.1).mpr Bool.false_ne_true))]
      rfl
    have hreg := tm_regions (i := 2670) (w := 1) (ret := 0) (regs := [(.rbp, .lit l), (.r15, .lit (24 * l))]) (words := [fw (1896 + 64 * l) (va 0), fw (912 + 24 * l) (va 1), fw (904 + 24 * l) (.ptr 1 0), ⟨2, 0, 8, .lit 1⟩, ⟨2, 8, 8, .lit 0⟩]) (labels := [(lOne, 2)]) (vregs := []) (bounds := []) (m0 := c.m0) (vs := vs) (rs := [(V 0 l, 24), (addrOf ProverAsm.Contract.Bus.BalanceCallees.oneLabel, 24)]) (ns := [24, 24]) rfl (Nat.le_of_ble_eq_true rfl)
    have wd : ∀ {o : Nat} {x : Sym}, hasWord (p4 l) S2 1 o x = true → ProverAsm.Runtime.WordAt st1.data.dmem (V 0 l + BitVec.ofNat 64 o) 8 (x.eval ((p4 l).envAt k (gh c.m0 ([(V 0 l, 24)] ++ [(addrOf ProverAsm.Contract.Bus.BalanceCallees.oneLabel, 24)]) vs) st.data)).toNat := fun hw ↦
      leaf_word hl1.1 hw ((congrArg (fun rs ↦ rs[1]?) hreg).trans rfl)
    have hP := h.write hE K.body (k := 0) (t := 0) (ys := [1]) (by decide) hl (by rw [h.size 0 (by decide) l hl, show (levelAt (levels1 c.a s) 0 l).size = lenOf c.a s l from values1_size c.a s l]; exact hpos) (K.fr.mono rfl) (fun x hx q hq hn ↦ ?_) (fun i hi ↦ ?_)
    · rw [← hv, put_put] at hP
      exact ⟨hl1.2.2, ⟨σ', hP⟩, (congrArg BitVec.toNat (hl1.1.regs _ _ d3)).trans (ofNat_nat hN), (congrArg BitVec.toNat (hl1.1.regs _ _ d6)).trans h9, hl1.1.regs _ _ d4, hl1.1.regs _ _ d5, hr1⟩
    · refine K.off q (mine_stk (bs := [x]) hE b (fun y hy ↦ List.mem_singleton.mp hy ▸ hx) (List.mem_singleton_self x) hq) fun p hp' h0 r hr' ↦ ?_
      obtain rfl := List.mem_singleton.mp hp'
      obtain rfl := (Option.some.inj hr')
      rw [show off (levB c V s 0 l).1 (24 * 0) = V 0 l from BitVec.add_zero _] at hn
      exact hn
    · obtain rfl : i = 0 := by simpa using hi
      rw [Nat.mul_zero, show off (off (V 0 l) 0) 0 = V 0 l by rw [off_off]; exact BitVec.add_zero _]
      exact ones_bytes (wd w1) (wd w2) (wd w3)

/-- **A side's end**: the next side, or the end of the pass. -/
theorem side_end (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (hl : l < 3) (hpc : st.pc = Host.addrOf (k + 2618)) (h : Pass c F B V G ts s sp σ' lines (doneL c.a s (l + 1)) st.data) (hbp : reg st.data .rbp = BitVec.ofNat 64 l)
    (hcx : reg st.data .rcx = off B.buf.1 (88 * (lbsOf c.a s).length)) (f608 : FW c st.data 608 (24 * l)) : Eventually (step1 Host.exe) (fun st' ↦ AtSd k c F B V G ts s sp lines (l + 1) st' ∧ Reaches st st') st := by
  obtain ⟨S, hw, a1, a2, a3, a4, a5⟩ := w9_ok
  have b := h.base.body
  let vs : List (BitVec 64) := [reg st.data .rbp, BitVec.ofNat 64 (24 * l)]
  have e24 : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (24 * l)) = BitVec.ofNat 64 (24 * (l + 1)) := by
    show BitVec.ofNat 64 24 + BitVec.ofNat 64 (24 * l) = _
    rw [← BitVec.ofNat_add, show 24 + 24 * l = 24 * (l + 1) by omega]
  have nL : ∀ {b : Bool}, CmpOp.eq.apply .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (24 * l))) (BitVec.ofNat 64 72) = b → (b = true ↔ l + 1 = 3) := fun hc ↦ by
    rw [eq_dec hc, decide_eq_true_iff, e24, ← BitVec.toNat_inj, ofNat_nat (by omega), ofNat_nat (by decide)]
    omega
  refine tm_walk hE b hS hp [] [] vs hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun _ h ↦ absurd h List.not_mem_nil) List.Pairwise.nil (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl1 hr1 hk1 ↦ .done _ ?_, fun st1 hl1 hr1 hk1 ↦ .done _ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hp'
    rfl
  · obtain rfl := List.mem_singleton.mp hw'
    exact ⟨rfl, fw_in f608 (ofNat_nat (by omega))⟩
  · have K := hk1 (o := 8) (δ' := 0) [] a2 rfl a1 rfl
    exact ⟨⟨⟨σ', h.keep hE K.body (K.stay0 hE b hall rfl rfl)⟩, .inr ⟨hl1.2.2, (nL hl1.2.1.1).mp rfl⟩⟩, hr1⟩
  · have K := hk1 (o := 8) (δ' := 0) [] a2 rfl a1 rfl
    have := mt (nL hl1.2.1.1).mpr Bool.false_ne_true
    refine ⟨⟨⟨σ', h.keep hE K.body (K.stay0 hE b hall rfl rfl)⟩, .inl ⟨hl1.2.2, by omega, ?_, (hl1.1.regs _ _ a4).trans e24, (hl1.1.regs _ _ a5).trans hcx⟩⟩, hr1⟩
    refine (hl1.1.regs _ _ a3).trans ?_
    show reg st.data .rbp + BitVec.ofNat 64 1 = _
    rw [hbp, ← BitVec.ofNat_add]

/-- **One side.** -/
theorem side_step (hp : Placed code k) (hE : AtEntry c) (hpi : ∀ cur, Spec (Kraken.label! productsIntoLabel) (ProductsIntoPre c.rt Sr cur) (ProductsIntoPost Sr cur)) (hfill : FillSpec c.rt Sr) (hSr : Sr + 2464 ≤ c.S) (hf : ∃ calls, leafJobAllocs calls)
    (hl : l < 3) (h : AtSd k c F B V G ts s sp lines l st) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ BalanceRefused k s0 st' ∨ AtSd k c F B V G ts s sp lines (l + 1) st' ∧ Reaches s0 st') st := by
  refine (side_start hp hE (by omega) hl h).bind fun st1 ⟨h1, r1⟩ ↦ (blocks_loop hp hE hfill hSr hf hl h1 (hr.trans r1) (Nat.zero_le _)).bind fun st2 h2 ↦ h2.elim (fun h ↦ .done _ (.inl h)) fun ⟨h2, r2⟩ ↦
    (side_vals hp hE (by omega) hl h2).bind fun st3 ⟨p3, ⟨σ3, h3⟩, hsi, h9, hbp, h15, r3⟩ ↦ ?_
  obtain ⟨xs, hxl, hxs, e4, e16⟩ := side_lists c.a s l
  obtain ⟨ht, hc⟩ := tail_cases c.a s l
  have v0 : levelAt (put (doneL c.a s l) 0 l (valsM c.a s l)) 0 l = valsM c.a s l := by rw [levelAt_put (by decide) (by decide), ite_eq_left ⟨rfl, rfl⟩]
  have v1 : levelAt (put (doneL c.a s l) 0 l (valsM c.a s l)) 1 l = (levels1 c.a s).fours l := by rw [levelAt_put (by decide) (by decide), ite_eq_right (by simp)]; exact doneL_self c.a s 1 l
  have z0 : (levelAt (put (doneL c.a s l) 0 l (valsM c.a s l)) 0 l).size = lenOf c.a s l := by rw [v0, valsM_size]
  have z1 : (levelAt (put (doneL c.a s l) 0 l (valsM c.a s l)) 1 l).size = (lenOf c.a s l + 3) / 4 := by rw [v1, fours1_size]
  have f := fours_step (xs := xs) (t := tailM c.a s l) hpi hp hE hSr hl h3 (by rw [z0]; exact hxl) (by rw [z0]; exact ht) (by rw [v0]; exact hxs) (by rw [z1]; omega) (by rw [z1]; omega) p3 (hsi.trans z0.symm) h9 hbp h15
  rw [z1, v1, ← e4] at f
  refine f.bind fun st4 ⟨p4, h4, hcx, hbp4, h154, f8, f104, f608, f16, r4⟩ ↦ ?_
  have u1 : levelAt (put (put (doneL c.a s l) 0 l (valsM c.a s l)) 1 l (foursM c.a s l)) 1 l = foursM c.a s l := by rw [levelAt_put (by decide) (by decide), ite_eq_left ⟨rfl, rfl⟩]
  have u2 : levelAt (put (put (doneL c.a s l) 0 l (valsM c.a s l)) 1 l (foursM c.a s l)) 2 l = (levels1 c.a s).sixteens l := by
    rw [levelAt_put (by decide) (by decide), ite_eq_right (by simp), levelAt_put (by decide) (by decide), ite_eq_right (by simp)]; exact doneL_self c.a s 2 l
  have y1 : (foursM c.a s l).size = (lenOf c.a s l + 3) / 4 := by rw [e4, size_writeAt, fours1_size]
  have y2 : ((levels1 c.a s).sixteens l).size = (lenOf c.a s l + 15) / 16 := sixteens1_size c.a s l
  have hyl := prods_len xs ((lenOf c.a s l + 3) / 4 - tailM c.a s l / 4)
  have hstop : (off B.buf.1 (88 * (lbsOf c.a s).length)).toNat < 2 ^ 64 := BitVec.isLt _
  have hN : lenOf c.a s l < 2 ^ 64 := z0 ▸ hsi.trans z0.symm ▸ BitVec.isLt _
  have g := sixteens_step (ys := prods xs ((lenOf c.a s l + 3) / 4 - tailM c.a s l / 4)) (t := tailM c.a s l) (X := (off B.buf.1 (88 * (lbsOf c.a s).length)).toNat) hpi hp hE hSr hl h4 (by rw [hyl, u1, y1]) (by rw [u1, y1]; omega) (fun i hi ↦ ?_) (by omega) (by rw [u2, y2]; omega)
    (by rw [hyl, u2, y2]; omega) p4 (hcx.trans hyl.symm) hbp4 h154 f8 (by rw [hyl]; exact f16) h4.stop hstop f104 f608
  · rw [u2, y2, ← e16] at g
    refine g.bind fun st5 ⟨p5, h5, hcx5, hbp5, f5, r5⟩ ↦ ?_
    rw [doneL_succ] at h5
    exact (side_end hp hE (by omega) hl p5 h5 hbp5 (BitVec.eq_of_toNat_eq hcx5) f5).mono fun st6 ⟨h6, r6⟩ ↦ .inr ⟨h6, r2.trans (r3.trans (r4.trans (r5.trans r6)))⟩
  · rw [u1, e4]
    have hi' := hi
    rw [hyl] at hi'
    refine getElem?_writeAt_hi (by omega) (by simp only [List.size_toArray, List.length_map]; omega) (by rw [fours1_size]; omega) ?_
    rw [Nat.add_sub_cancel_left]
    simp [hi]

/-- **The serial pass**: from the cut after the dispatch to the cut with every leaf and every product, or to a refused allocation. -/
theorem to_leaves (hp : Placed code k) (hE : AtEntry c) (hpi : ∀ cur, Spec (Kraken.label! productsIntoLabel) (ProductsIntoPre c.rt Sr cur) (ProductsIntoPost Sr cur)) (hfill : FillSpec c.rt Sr) (hSr : Sr + 2464 ≤ c.S) (hf : ∃ calls, leafJobAllocs calls)
    (hpc : st.pc = Host.addrOf (k + 2588)) (h : AtFilled c F B V G ts s sp σ' lines st.data) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ BalanceRefused k s0 st' ∨ st'.pc = Host.addrOf (k + 3089) ∧ (∃ σ2, AtLeaves c F B V G ts s sp σ2 lines st'.data) ∧ Reaches s0 st') st := by
  refine (pass_start hp hE (by omega) hpc h).bind fun st1 ⟨h1, r1⟩ ↦ (side_step hp hE hpi hfill hSr hf (by decide) h1 (hr.trans r1)).bind fun st2 h2 ↦ h2.elim (fun h ↦ .done _ (.inl h)) fun ⟨h2, r2⟩ ↦
    (side_step hp hE hpi hfill hSr hf (by decide) h2 r2).bind fun st3 h3 ↦ h3.elim (fun h ↦ .done _ (.inl h)) fun ⟨h3, r3⟩ ↦ (side_step hp hE hpi hfill hSr hf (by decide) h3 r3).mono fun st4 h4 ↦ h4.imp_right fun ⟨h4, r4⟩ ↦ ?_
  obtain ⟨⟨σ2, P⟩, ⟨-, hlt, -⟩ | ⟨hpc4, -⟩⟩ := h4
  · exact absurd hlt (by decide)
  have hz : ∀ k' < 3, ∀ l' < 3, (levelAt (levels2 c.a s) k' l').size = (levelAt (levels1 c.a s) k' l').size := fun k' hk' l' hl' ↦ by rw [← doneL_three c.a s hl']; exact P.size k' hk' l' hl'
  have hb : levBlocks V (levels2 c.a s) = levBlocks V (levels1 c.a s) := List.flatMap_congr fun k' hk' ↦ List.flatMap_congr fun l' hl' ↦ by
    rw [show levCap (levels2 c.a s) k' l' = levCap (levels1 c.a s) k' l' by unfold levCap; rw [hz k' (List.mem_range.mp hk') l' (List.mem_range.mp hl')]]
  refine ⟨hpc4, ⟨σ2, by rw [hb]; exact P.base, P.blocks, fun k' hk' l' hl' ↦ ?_, P.groups, P.tasks, P.nBlocks, P.stop, P.bytes, P.first⟩, r4⟩
  have := P.levels k' hk' l' hl'
  have hc : levCap (levels2 c.a s) k' l' = levCap (doneL c.a s 3) k' l' := by unfold levCap; rw [doneL_three c.a s hl']
  rw [hc, ← doneL_three c.a s hl']
  exact this

end

#guard_axioms to_leaves

end

end ProverAsm.Bus.X64.Balance.Serial
