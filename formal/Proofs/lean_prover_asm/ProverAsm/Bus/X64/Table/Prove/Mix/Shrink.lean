module

public import ProverAsm.Bus.X64.Table.Prove.Window
public import ProverAsm.Bus.X64.Table.Prove.RoundKeep
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Table.Prove.Mix.ShrinkWalks
import all ProverAsm.Bus.X64.Table.Prove.Mix.ShrinkWalks
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The weights of the next round (2931 to 2963)

`shrink`: the code halves the number of weights, each the sum of two. `Half t`: the first `t` words of the lower half have been added to.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Mix

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Mle (F192.ofE)
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- The ranges of the frame that this part writes. -/
def shrinkL : List (Nat × Nat) :=
  [(384, 400), (480, 496), (224, 232), (32, 33), (96, 97), (160, 161), (352, 353), (1120, 1121), (1312, 1313), (320, 321), (544, 545), (896, 897), (1024, 1025), (1440, 1441), (1088, 1089), (1408, 1409), (1376, 1377),
    (1760, 1761), (1728, 1729), (1632, 1633), (1824, 1825)]

/-- **The first `t` words of the lower half are sums**, the others and the upper half as they were. `p` is the weights' address, `h` the half. -/
def Half (p : BitVec 64) (xs : List E) (h t : Nat) (d : DataMem) : Prop :=
  ∀ w < 3 * h, ProverAsm.Runtime.WordAt d (off p (8 * w)) 8 (if w < t then limbW xs w ^^^ limbW xs (3 * h + w) else limbW xs w).toNat ∧
    ProverAsm.Runtime.WordAt d (off p (24 * h + 8 * w)) 8 (limbW xs (3 * h + w)).toNat

/-- **The weights are halved** (2963). `m` is the state at 2931. RAX has the half; the messages' low limbs and high limbs are in the frame. -/
structure Shrunk [Kraken.Labels] (c : TCall) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own bs : List (BitVec 64 × Nat)) (p : BitVec 64) (xs : List E) (m m' : MachineData) : Prop where
  kept : KeptC c (depth c.m0) σ' lines own m'
  stay : Stay c shrinkL bs m m'
  rax : reg m' .rax = BitVec.ofNat 64 (xs.length / 2)
  r11 : reg m' .r11 = reg m .r11
  r15 : reg m' .r15 = reg m .r15
  mm0 : ∀ j < 2, ProverAsm.Runtime.WordAt m'.dmem (gf c.m0 (480 + 8 * j)) 8 (lane64 (m.zmms.get512 .mm0) j).toNat
  mm1 : ∀ j < 2, ProverAsm.Runtime.WordAt m'.dmem (gf c.m0 (384 + 8 * j)) 8 (lane64 (m.zmms.get512 .mm1) j).toNat
  half : Half p xs (xs.length / 2) (3 * (xs.length / 2)) m'.dmem

end

theorem lanes_any [Kraken.Labels] {env : Env} {i : Nat} (x : BitVec 512) (h : ∀ j < 8, env.vars (i + j) = lane64 x j) : VecOk env (lanes8 i) x := fun j hj ↦ by
  have hj : j < 8 := by omega
  rw [← h j hj]
  interval_cases j <;> rfl

def sumOk (S : SState) : Bool := QuietAt S 8 [(384, 400), (480, 496)] && decide (S.reg .r15 = some (.var 19)) && decide (S.reg .r11 = some (.var 20)) && decide (S.reg .rax = some (.bin .shr .W64 (.var 21) (.lit 1))) &&
  hasWord sumT S 0 488 (.var 30) && hasWord sumT S 0 496 (.var 31) && hasWord sumT S 0 392 (.var 38) && hasWord sumT S 0 400 (.var 39)

theorem sum_ok : (sumOk wSum.S0 && sumOk wSum.S1 && sumOk wSum.S2) = true := by decide +kernel

/-- The lesser of the half and what is over it. -/
abbrev minS : Sym := .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.var 21) (.bin .shr .W64 (.var 21) (.lit 1))) (.bin .shr .W64 (.var 21) (.lit 1)))) (.bin .shr .W64 (.var 21) (.lit 1)) (.bin .sub .W64 (.var 21) (.bin .shr .W64 (.var 21) (.lit 1)))

theorem min_eval [Kraken.Labels] {env : Env} {n : Nat} (hn : n < 2 ^ 62) (h : env.vars 21 = BitVec.ofNat 64 n) : (Sym.bin .shr .W64 (.var 21) (.lit 1)).eval env = BitVec.ofNat 64 (n / 2) ∧ minS.eval env = BitVec.ofNat 64 (n / 2) := by
  have e1 : (Sym.bin .shr .W64 (.var 21) (.lit 1)).eval env = BitVec.ofNat 64 (n / 2) := by
    show BinOp.shr.apply .W64 (env.vars 21) (BitVec.ofNat 64 1) = _
    rw [h, shr64 _ (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, ofNat_word (by omega), ofNat_word (by omega), Nat.shiftRight_eq_div_pow]
  refine ⟨e1, ?_⟩
  have e2 : (Sym.bin .sub .W64 (.var 21) (.bin .shr .W64 (.var 21) (.lit 1))).eval env = BitVec.ofNat 64 (n - n / 2) := by
    show BinOp.sub.apply .W64 (env.vars 21) ((Sym.bin .shr .W64 (.var 21) (.lit 1)).eval env) = _
    rw [e1, h, sub64]
    apply BitVec.eq_of_toNat_eq
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [ofNat_word (by omega), ofNat_word (by omega)]; omega), ofNat_word (by omega), ofNat_word (by omega), ofNat_word (by omega)]
  have e3 : minS.eval env = if (!CmpOp.ult.apply .W64 ((Sym.bin .sub .W64 (.var 21) (.bin .shr .W64 (.var 21) (.lit 1))).eval env) ((Sym.bin .shr .W64 (.var 21) (.lit 1)).eval env)) = true
    then (Sym.bin .shr .W64 (.var 21) (.lit 1)).eval env else (Sym.bin .sub .W64 (.var 21) (.bin .shr .W64 (.var 21) (.lit 1))).eval env := rfl
  rw [e3, e1, e2, ult64, ofNat_word (by omega), ofNat_word (by omega)]
  rw [show decide (n - n / 2 < n / 2) = false from decide_eq_false (by omega)]
  rfl

/-- What the walk for many pairs leaves, at each of its ends. -/
def manyOk (lf : Leaf) : Bool :=
  QuietAt lf.S 8 (shrinkL.drop 2) && decide (lf.S.reg .r15 = some (.var 19)) && decide (lf.S.reg .r11 = some (.var 20)) && decide (lf.S.reg .rax = some (.var 24)) && decide (lf.S.reg .rcx = some (.var 25)) &&
  match lf.stop with
  | .at 2954 => decide (lf.S.reg .rdx = some (.bin .add .W64 (.lit 16) (.var 22))) &&
      decide (lf.S.reg .rsi = some (.bin .add .W64 (.bin .mul .W64 (.var 24) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 24) (.lit 8)) (.lit 2))))
  | .at 5038 => decide (lf.S.reg .rdx = some (.var 22)) && decide (lf.S.reg .rsi = some (.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 24) (.lit 2))) (.lit 8)))) &&
      decide (lf.S.reg .rdi = some (.bin .add .W64 (.bin .and .W64 (.bin .mul .W64 (.var 25) (.lit 8)) (.lit 18446744073709551584)) (.bin .mul .W64 (.bin .and .W64 (.bin .mul .W64 (.var 25) (.lit 8)) (.lit 18446744073709551584)) (.lit 2)))) &&
      decide (lf.S.reg .r9 = some (.lit 0)) && decide (lf.S.reg .r8 = some (.bin .and .W64 (.lit 288230376151711740) (.var 25)))
  | _ => false

theorem many_run : ∃ lv, run tableCode ProverX64V3Clmul.Bus.TableSumcheckProve.jumpTargets [2954, 5038] manyT.i manyT.S = some lv ∧ lv.all manyOk = true := ⟨_, wMany, by decide +kernel⟩

section
variable [Host] {c : TCall} {k : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own bs : List (BitVec 64 × Nat)} {p : BitVec 64} {xs : List E} {cap h : Nat} {m1 : MachineData} {st : MachineState}

omit [Host] in
/-- **More words are sums**: the code wrote `K` of them, and no other byte of the weights. -/
theorem half_more {d d' : DataMem} {t K : Nat} (hH : Half p xs h t d) (hK : t + K ≤ 3 * h) (hcap : 48 * h ≤ 24 * cap)
    (hs : ∀ i < 24 * cap, (i < 8 * t ∨ 8 * t + 8 * K ≤ i) → d'.get? (off p i) = d.get? (off p i))
    (hn : ∀ j < K, ProverAsm.Runtime.WordAt d' (off p (8 * (t + j))) 8 (limbW xs (t + j) ^^^ limbW xs (3 * h + (t + j))).toNat) : Half p xs h (t + K) d' := fun w hw ↦ by
  have kp : ∀ {o v : Nat}, o + 8 ≤ 24 * cap → (o + 8 ≤ 8 * t ∨ 8 * t + 8 * K ≤ o) → ProverAsm.Runtime.WordAt d (off p o) 8 v → ProverAsm.Runtime.WordAt d' (off p o) 8 v := fun {o v} h1 h2 hv ↦ hv.of_agree fun i hi ↦ by
    have := hs (o + i) (by omega) (by omega)
    rwa [off, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  refine ⟨?_, kp (by omega) (by omega) (hH w hw).2⟩
  by_cases h1 : w < t
  · have := (hH w hw).1
    rw [ite_eq_left h1] at this
    rw [ite_eq_left (by omega)]
    exact kp (by omega) (by omega) this
  by_cases h2 : w < t + K
  · rw [ite_eq_left h2]
    have := hn (w - t) (by omega)
    rwa [show t + (w - t) = w by omega] at this
  · have := (hH w hw).1
    rw [ite_eq_right h1] at this
    rw [ite_eq_right h2]
    exact kp (by omega) (by omega) this

/-- **Inside the sums**: `t` words are done, `m1` is the state before them. -/
structure Core (c : TCall) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own bs : List (BitVec 64 × Nat)) (p : BitVec 64) (xs : List E) (h t : Nat) (m1 m' : MachineData) : Prop where
  kept : KeptC c (depth c.m0) σ' lines own m'
  stay : Stay c (shrinkL.drop 2) bs m1 m'
  rbp : reg m1 .rbp = rspOf c.m0 - 8#64
  rax : reg m' .rax = BitVec.ofNat 64 h
  r11 : reg m' .r11 = reg m1 .r11
  r15 : reg m' .r15 = reg m1 .r15
  half : Half p xs h t m'.dmem

/-- What is fixed while the sums are made: the weights' block. -/
structure Blk (own bs : List (BitVec 64 × Nat)) (p : BitVec 64) (cap h : Nat) : Prop where
  mem : (p, 24 * cap) ∈ own
  sub : ∀ x ∈ bs, x ∈ own
  not : (p, 24 * cap) ∉ bs
  cap : 48 * h ≤ 24 * cap

/-- **Two windows of the weights**, of `n` bytes each, as regions of a template. -/
theorem windows (H : HomeC c) (hk : KeptC c (depth c.m0) σ' lines own st.data) (B : Blk own bs p cap h) {t n : Nat} (h0 : 0 < n) (hn : 8 * t + n ≤ 24 * h) :
    (∀ r ∈ [(off p (8 * t), n), (off p (24 * h + 8 * t), n)], Seen c.S c.m0 st.data.dmem r) ∧ Apart (off p (8 * t)) n (off p (24 * h + 8 * t)) n := by
  have hs := own_seen H hk B.mem
  have hw := (own_live hk B.mem).2.2.2.2.2
  have hc := B.cap
  simp only at hw
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hs.part (by simp only; omega) h0
    · rw [List.mem_singleton.mp hr]
      exact hs.part (by simp only; omega) h0
  · have e1 : (off p (8 * t)).toNat = p.toNat + 8 * t := toNat_add_ofNat _ _ (by omega)
    have e2 : (off p (24 * h + 8 * t)).toNat = p.toNat + (24 * h + 8 * t) := toNat_add_ofNat _ _ (by omega)
    unfold Apart
    omega

def pairOk (S : SState) : Bool := WinAt S 8 [] (1, 0, 24) && decide (S.reg .r15 = some (.var 19)) && decide (S.reg .r11 = some (.var 20)) && decide (S.reg .rax = some (.var 24)) && decide (S.reg .rdx = some (.ptr 1 40)) &&
  decide (S.reg .rsi = some (.var 26)) && decide (S.reg .rcx = some (.bin .sub .W64 (.var 25) (.lit 1))) && (List.range 3).all fun j ↦ hasWord pairT S 1 (8 * j) (.bin .xor .W64 (.var (30 + j)) (.var (33 + j)))

omit [Host] in
theorem pair_ok : pairOk wPair.S0 = true := by decide +kernel

/-- **At the head of the loop over pairs** (2954), `t` pairs done. -/
structure Pairs (c : TCall) (k : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own bs : List (BitVec 64 × Nat)) (p : BitVec 64) (xs : List E) (h t : Nat) (m1 : MachineData) (st : MachineState) : Prop where
  lt : t < h
  pc : st.pc = Host.addrOf (k + 2954)
  core : Core c σ' lines own bs p xs h (3 * t) m1 st.data
  rdx : reg st.data .rdx = off p (24 * t + 16)
  rsi : reg st.data .rsi = BitVec.ofNat 64 (24 * h)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (h - t)

/-- All sums are made (2963). -/
def Sums2 (c : TCall) (k : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own bs : List (BitVec 64 × Nat)) (p : BitVec 64) (xs : List E) (h : Nat) (m1 : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 2963) ∧ Core c σ' lines own bs p xs h (3 * h) m1 st.data

theorem pair (H : HomeC c) (hp : Placed tableCode k) (B : Blk own bs p cap h) {t : Nat} (hh : h < 2 ^ 56) (P : Pairs c k σ' lines own bs p xs h t m1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ Pairs c k σ' lines own bs p xs h (t + 1) m1 st' ∨ Sums2 c k σ' lines own bs p xs h m1 st') st := by
  obtain ⟨ht, hpc, C, hdx, hsi, hcx⟩ := P
  have hk := C.kept
  obtain ⟨hsn, hap⟩ := windows (st := st) H hk B (t := 3 * t) (n := 24) (by decide) (by omega)
  have hbp := C.stay.rbp.trans C.rbp
  let L := fun j ↦ limbW xs (3 * t + j)
  let U := fun j ↦ limbW xs (3 * h + (3 * t + j))
  let vs : List (BitVec 64) := [reg m1 .r15, reg m1 .r11, 0, 0, 0, BitVec.ofNat 64 h, BitVec.ofNat 64 (h - t), BitVec.ofNat 64 (24 * h), off p (8 * (3 * t)), off p (24 * h + 8 * (3 * t)), 0, L 0, L 1, L 2, U 0, U 1, U 2]
  let env := pairT.envAt k (gh c vs) st.data
  have hrs : pairT.regions (gh c vs) = frameReg c.m0 :: [(off p (8 * (3 * t)), 24), (off p (24 * h + 8 * (3 * t)), 24)] := rfl
  have hsep : SepRo pairT.ro 1 [(off p (8 * (3 * t)), 24), (off p (24 * h + 8 * (3 * t)), 24)] := ⟨⟨.inr hap, trivial⟩, trivial, trivial⟩
  have off2 : ∀ a b : Nat, off p a + BitVec.ofNat 64 b = off p (a + b) := fun a b ↦ off_off p a b
  have lw : ∀ j < 3, ProverAsm.Runtime.WordAt st.data.dmem (off p (8 * (3 * t)) + BitVec.ofNat 64 (8 * j)) 8 (L j).toNat ∧ ProverAsm.Runtime.WordAt st.data.dmem (off p (24 * h + 8 * (3 * t)) + BitVec.ofNat 64 (8 * j)) 8 (U j).toNat := fun j hj ↦ by
    have := C.half (3 * t + j) (by omega)
    rw [ite_eq_right (by omega)] at this
    rw [off2, off2, show 24 * h + 8 * (3 * t) + 8 * j = 24 * h + 8 * (3 * t + j) by omega, show 8 * (3 * t) + 8 * j = 8 * (3 * t + j) by omega]
    exact this
  have hregs : AllOf (fun q : Reg64 × Sym ↦ reg st.data q.1 = q.2.eval env) pairT.regs :=
    ⟨(hk.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, hbp, C.r15, C.r11, hdx.trans ((off2 _ _).trans (by rw [show 8 * (3 * t) + 16 = 24 * t + 16 by omega])).symm, hsi, C.rax, hcx, trivial⟩
  have hwords : AllOf (fun w : Write ↦ ByteWord st.data.dmem (env.base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval env)) pairT.words :=
    ⟨.of (lw 0 (by decide)).1 rfl, .of (lw 1 (by decide)).1 rfl, .of (lw 2 (by decide)).1 rfl, .of (lw 0 (by decide)).2 rfl, .of (lw 1 (by decide)).2 rfl, .of (lw 2 (by decide)).2 rfl, trivial⟩
  have key : ∀ (lf : Leaf) (st' : MachineState), lf.S = wPair.S0 → lf.Holds env k st' → Core c σ' lines own bs p xs h (3 * (t + 1)) m1 st'.data ∧ reg st'.data .rdx = off p (24 * (t + 1) + 16) ∧
      reg st'.data .rsi = BitVec.ofNat 64 (24 * h) ∧ reg st'.data .rcx = BitVec.ofNat 64 (h - (t + 1)) := fun lf st' e hl ↦ by
    obtain ⟨lc, lS, lp⟩ := lf
    obtain rfl : lS = wPair.S0 := e
    have ok := pair_ok
    simp only [pairOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩, o8⟩ := ok
    have hc := B.cap
    obtain ⟨k1, s1, q1⟩ := win_leaf H hk hbp hrs hsn hsep hl o1 (f' := depth c.m0) (by omega) B.mem (a := 8 * (3 * t)) (n := 24) rfl (by simp only; omega) le_rfl
    have s1 := s1 bs B.sub B.not
    refine ⟨⟨k1, (C.stay.trans s1 fun _ h ↦ h).more (fun r hr ↦ (List.mem_append.mp hr).elim id fun hr ↦ absurd hr List.not_mem_nil), C.rbp, tmpl_reg hl o4, tmpl_reg hl o3, tmpl_reg hl o2, ?_⟩, ?_, tmpl_reg hl o6, ?_⟩
    · refine half_more (t := 3 * t) (K := 3) C.half (by omega) hc (fun i hi hx ↦ q1 i hi (by omega)) fun j hj ↦ ?_
      have := leaf_word hl.1 (o8 j hj) (show (pairT.regions (gh c vs))[1]? = some (off p (8 * (3 * t)), 24) from rfl)
      rw [off2, show 8 * (3 * t) + 8 * j = 8 * (3 * t + j) by omega] at this
      have e : (Sym.bin .xor .W64 (.var (30 + j)) (.var (33 + j))).eval env = L j ^^^ U j := (xor64 _ _).trans (by interval_cases j <;> rfl)
      change ProverAsm.Runtime.WordAt _ _ 8 ((Sym.bin .xor .W64 (.var (30 + j)) (.var (33 + j))).eval env).toNat at this
      rwa [e] at this
    · exact (tmpl_reg hl o5).trans ((off2 _ _).trans (by rw [show 8 * (3 * t) + 40 = 24 * (t + 1) + 16 by omega]))
    · refine (tmpl_reg hl o7).trans ?_
      show BinOp.sub.apply .W64 (BitVec.ofNat 64 (h - t)) (BitVec.ofNat 64 1) = _
      rw [sub64]
      apply BitVec.eq_of_toNat_eq
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [ofNat_word (by omega), ofNat_word (by omega)]; omega), ofNat_word (by omega), ofNat_word (by omega), ofNat_word (by omega)]
      omega
  have test : CmpOp.eq.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 (h - t)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (t + 1 = h) := by
    rw [sub64, eq64]
    refine decide_eq_decide.mpr ⟨fun hx ↦ ?_, fun hx ↦ by rw [show h - t = 1 by omega]; rfl⟩
    have := congrArg BitVec.toNat hx
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [ofNat_word (by omega), ofNat_word (by omega)]; omega), ofNat_word (by omega), ofNat_word (by omega), ofNat_word (by omega)] at this
    omega
  refine tmpl_walk H hk hp wPair hrs hsn hsep hpc (fun _ hm ↦ mem_of_allOf hregs hm) (fun _ hm ↦ mem_of_allOf hwords hm) (fun _ h ↦ by cases h) (fun q hq ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    ⟨trivial, trivial, trivial⟩ (Reaches.refl _) ⟨fun st1 hl1 _ ↦ .done _ (.inl ?_), fun st1 hl1 _ ↦ .done _ (.inr ?_), trivial⟩
  · rw [List.mem_singleton.mp hq]
    show BinOp.add.apply .W64 (off p (8 * (3 * t)) + BitVec.ofNat 64 16) (BitVec.ofNat 64 (24 * h)) = off p (24 * h + 8 * (3 * t)) + BitVec.ofNat 64 16
    rw [add64, off2, off2, off2, show 8 * (3 * t) + 16 + 24 * h = 24 * h + 8 * (3 * t) + 16 by omega]
  · obtain ⟨a1, a2, a3, a4⟩ := key _ _ rfl hl1
    have hc := hl1.2.1.1
    change (!CmpOp.eq.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 (h - t)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = true at hc
    rw [test] at hc
    have hne : t + 1 ≠ h := by simpa using hc
    exact ⟨by omega, hl1.2.2, a1, a2, a3, a4⟩
  · obtain ⟨a1, -⟩ := key _ _ rfl hl1
    have hc := hl1.2.1.1
    change (!CmpOp.eq.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 (h - t)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = false at hc
    rw [test] at hc
    have hne : t + 1 = h := by simpa using hc
    exact ⟨hl1.2.2, hne ▸ a1⟩

/-- **The loop over pairs.** -/
theorem pairs (H : HomeC c) (hp : Placed tableCode k) (B : Blk own bs p cap h) {t : Nat} (hh : h < 2 ^ 56) (P : Pairs c k σ' lines own bs p xs h t m1 st) :
    Eventually (step1 Host.exe) (Sums2 c k σ' lines own bs p xs h m1) st :=
  loop_down (Inv := fun n st ↦ ∃ t, n = h - t ∧ Pairs c k σ' lines own bs p xs h t m1 st) (fun n st ⟨t, hn, P⟩ ↦ (pair H hp B hh P).mono fun _ hx ↦ hx.imp (fun P' ↦ ⟨h - (t + 1), by have := P.lt; omega, t + 1, rfl, P'⟩) id)
    (h - t) st ⟨t, rfl, P⟩

/-! ## By vectors -/

omit [Host] in
/-- A mask of the bits from `a` up to `b`. -/
theorem and_mask {x y : BitVec 64} {a b : Nat} (hab : a ≤ b) (hy : y.toNat = (2 ^ (b - a) - 1) * 2 ^ a) (hx : x.toNat < 2 ^ b) : (x &&& y).toNat = x.toNat / 2 ^ a * 2 ^ a := by
  rw [BitVec.toNat_and, hy]
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h1 : a ≤ i
  · rw [Nat.sub_add_cancel h1]
    by_cases h2 : i < b
    · simp [h1, show i - a < b - a by omega]
    · have : x.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [h1]

def fourOk (S : SState) : Bool := WinAt S 8 [] (1, 0, 96) && decide (S.reg .r15 = some (.var 19)) && decide (S.reg .r11 = some (.var 20)) && decide (S.reg .rax = some (.var 24)) &&
  (List.range 12).all fun j ↦ hasWord fourT S 1 (8 * j) (.bin .xor .W64 (.var (30 + j)) (.var (42 + j)))

omit [Host] in
theorem four_ok : (fourOk wFour.S0 && fourOk wFour.S1 && fourOk wFour.S2) = true := by decide +kernel

def fourBack (S : SState) : Bool := decide (S.reg .rcx = some (.var 25)) && decide (S.reg .rdx = some (.var 22)) && decide (S.reg .rsi = some (.var 29)) && decide (S.reg .rdi = some (.var 23)) &&
  decide (S.reg .r8 = some (.var 21)) && decide (S.reg .r9 = some (.bin .add .W64 (.lit 96) (.var 26)))

omit [Host] in
theorem four_back : fourBack wFour.S0 = true := by decide +kernel

def fourPair (S : SState) : Bool := decide (S.reg .rcx = some (.bin .sub .W64 (.var 25) (.var 21))) &&
  decide (S.reg .rdx = some (.bin .add .W64 (.lit 16) (.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 21) (.lit 2))) (.lit 8))))) &&
  decide (S.reg .rsi = some (.bin .add .W64 (.bin .mul .W64 (.var 24) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 24) (.lit 8)) (.lit 2))))

omit [Host] in
theorem four_pair : fourPair wFour.S1 = true := by decide +kernel

/-- **At the head of the loop over four pairs** (5038), `i` turns done. -/
structure Fours (c : TCall) (k : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own bs : List (BitVec 64 × Nat)) (p : BitVec 64) (xs : List E) (h i : Nat) (m1 : MachineData) (st : MachineState) : Prop where
  lt : i < h / 4
  pc : st.pc = Host.addrOf (k + 5038)
  core : Core c σ' lines own bs p xs h (12 * i) m1 st.data
  rdx : reg st.data .rdx = p
  rsi : reg st.data .rsi = off p (24 * h)
  rcx : reg st.data .rcx = BitVec.ofNat 64 h
  r8 : reg st.data .r8 = BitVec.ofNat 64 (h / 4 * 4)
  rdi : reg st.data .rdi = BitVec.ofNat 64 (96 * (h / 4))
  r9 : reg st.data .r9 = BitVec.ofNat 64 (96 * i)

omit [Host] in
theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨fun hx ↦ by rw [← ofNat_word ha, hx, ofNat_word hb], fun hx ↦ by rw [hx]⟩

omit [Host] in
/-- Twenty-four times a word, by the code's two ways. -/
theorem times24 (n : Nat) : BinOp.add.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (24 * n) ∧
    BinOp.mul.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 n) (BinOp.mul.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (24 * n) := by
  rw [add64, mul64, mul64, mul64, add64, mul64, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  exact ⟨congrArg _ (by omega), congrArg _ (by omega)⟩

theorem four (H : HomeC c) (hp : Placed tableCode k) (B : Blk own bs p cap h) {i : Nat} (hh : h < 2 ^ 56) (P : Fours c k σ' lines own bs p xs h i m1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ Fours c k σ' lines own bs p xs h (i + 1) m1 st' ∨ Pairs c k σ' lines own bs p xs h (h / 4 * 4) m1 st' ∨ Sums2 c k σ' lines own bs p xs h m1 st') st := by
  obtain ⟨hi, hpc, C, hdx, hsi, hcx, h8, hdi, h9⟩ := P
  have hk := C.kept
  obtain ⟨hsn, hap⟩ := windows (st := st) H hk B (t := 12 * i) (n := 96) (by decide) (by omega)
  have hbp := C.stay.rbp.trans C.rbp
  let L := fun j ↦ limbW xs (12 * i + j)
  let U := fun j ↦ limbW xs (3 * h + (12 * i + j))
  let vs : List (BitVec 64) := [reg m1 .r15, reg m1 .r11, BitVec.ofNat 64 (h / 4 * 4), p, BitVec.ofNat 64 (96 * (h / 4)), BitVec.ofNat 64 h, BitVec.ofNat 64 h, BitVec.ofNat 64 (96 * i), off p (8 * (12 * i)), off p (24 * h + 8 * (12 * i)),
    off p (24 * h)] ++ (List.range 12).map L ++ (List.range 12).map U
  let env := fourT.envAt k (gh c vs) st.data
  have hrs : fourT.regions (gh c vs) = frameReg c.m0 :: [(off p (8 * (12 * i)), 96), (off p (24 * h + 8 * (12 * i)), 96)] := rfl
  have hsep : SepRo fourT.ro 1 [(off p (8 * (12 * i)), 96), (off p (24 * h + 8 * (12 * i)), 96)] := ⟨⟨.inr hap, trivial⟩, trivial, trivial⟩
  have off2 : ∀ a b : Nat, off p a + BitVec.ofNat 64 b = off p (a + b) := fun a b ↦ off_off p a b
  have evL : ∀ j < 12, (Sym.var (30 + j)).eval env = L j := fun j hj ↦ by interval_cases j <;> rfl
  have evU : ∀ j < 12, (Sym.var (42 + j)).eval env = U j := fun j hj ↦ by interval_cases j <;> rfl
  have lw : ∀ j < 12, ProverAsm.Runtime.WordAt st.data.dmem (off p (8 * (12 * i)) + BitVec.ofNat 64 (8 * j)) 8 (L j).toNat ∧ ProverAsm.Runtime.WordAt st.data.dmem (off p (24 * h + 8 * (12 * i)) + BitVec.ofNat 64 (8 * j)) 8 (U j).toNat := fun j hj ↦ by
    have := C.half (12 * i + j) (by omega)
    rw [ite_eq_right (by omega)] at this
    rw [off2, off2, show 24 * h + 8 * (12 * i) + 8 * j = 24 * h + 8 * (12 * i + j) by omega, show 8 * (12 * i) + 8 * j = 8 * (12 * i + j) by omega]
    exact this
  have hregs : AllOf (fun q : Reg64 × Sym ↦ reg st.data q.1 = q.2.eval env) fourT.regs :=
    ⟨(hk.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, hbp, C.r15, C.r11, hdx, hsi, h9, hdi, h8, C.rax, hcx, trivial⟩
  have hwords : ∀ w ∈ fourT.words, ByteWord st.data.dmem (env.base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval env) := fun w hw ↦ by
    rcases List.mem_append.mp hw with hw | hw <;> obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw <;> have hj := List.mem_range.mp hj
    · exact .of (lw j hj).1 (congrArg BitVec.toNat (evL j hj))
    · exact .of (lw j hj).2 (congrArg BitVec.toNat (evU j hj))
  have key : ∀ (lf : Leaf) (st' : MachineState), fourOk lf.S = true → lf.Holds env k st' → Core c σ' lines own bs p xs h (12 * (i + 1)) m1 st'.data := fun lf st' ok hl ↦ by
    simp only [fourOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ok
    obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o8⟩ := ok
    have hc := B.cap
    obtain ⟨k1, s1, q1⟩ := win_leaf H hk hbp hrs hsn hsep hl o1 (f' := depth c.m0) (by omega) B.mem (a := 8 * (12 * i)) (n := 96) rfl (by simp only; omega) le_rfl
    have s1 := s1 bs B.sub B.not
    refine ⟨k1, (C.stay.trans s1 fun _ h ↦ h).more (fun r hr ↦ (List.mem_append.mp hr).elim id fun hr ↦ absurd hr List.not_mem_nil), C.rbp, tmpl_reg hl o4, tmpl_reg hl o3, tmpl_reg hl o2, ?_⟩
    refine half_more (t := 12 * i) (K := 12) C.half (by omega) hc (fun i hi hx ↦ q1 i hi (by omega)) fun j hj ↦ ?_
    have := leaf_word hl.1 (o8 j hj) (show (fourT.regions (gh c vs))[1]? = some (off p (8 * (12 * i)), 96) from rfl)
    rw [off2, show 8 * (12 * i) + 8 * j = 8 * (12 * i + j) by omega] at this
    have e : (Sym.bin .xor .W64 (.var (30 + j)) (.var (42 + j))).eval env = L j ^^^ U j := (xor64 _ _).trans (by rw [evL j hj, evU j hj])
    change ProverAsm.Runtime.WordAt _ _ 8 ((Sym.bin .xor .W64 (.var (30 + j)) (.var (42 + j))).eval env).toNat at this
    rwa [e] at this
  have e9 : (Sym.bin .add .W64 (.lit 96) (.var 26)).eval env = BitVec.ofNat 64 (96 * (i + 1)) := by
    show BinOp.add.apply .W64 (BitVec.ofNat 64 96) (BitVec.ofNat 64 (96 * i)) = _
    rw [add64, ← BitVec.ofNat_add]
    exact congrArg _ (by omega)
  have test : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (96 * (h / 4))) ((Sym.bin .add .W64 (.lit 96) (.var 26)).eval env) = decide (i + 1 = h / 4) := by
    rw [e9, eq64]
    exact decide_eq_decide.mpr ((ofNat_inj (by omega) (by omega)).trans (by omega))
  have test2 : CmpOp.eq.apply .W64 (BitVec.ofNat 64 h) (BitVec.ofNat 64 (h / 4 * 4)) = decide (h = h / 4 * 4) := by
    rw [eq64]
    exact decide_eq_decide.mpr (ofNat_inj (by omega) (by omega))
  have ok := four_ok
  simp only [Bool.and_eq_true] at ok
  refine tmpl_walk H hk hp wFour hrs hsn hsep hpc (fun _ hm ↦ mem_of_allOf hregs hm) hwords (fun _ h ↦ by cases h) (fun q hq ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    ⟨trivial, trivial, trivial, trivial⟩ (Reaches.refl _) ⟨fun st1 hl1 _ ↦ .done _ (.inl ?_), fun st1 hl1 _ ↦ .done _ (.inr (.inl ?_)), fun st1 hl1 _ ↦ .done _ (.inr (.inr ?_)), trivial⟩
  · have e96 : ∀ b : Nat, off p b + BitVec.ofNat 64 (96 * i) = off p (b + 8 * (12 * i)) + BitVec.ofInt 64 0 := fun b ↦ by
      rw [off2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show b + 96 * i = b + 8 * (12 * i) by omega]
    have o0 : off p 0 = p := BitVec.add_zero p
    rcases List.mem_cons.mp hq with rfl | hq
    · have := e96 0
      rw [Nat.zero_add, o0] at this
      exact (add64 _ _).trans this
    · rw [List.mem_singleton.mp hq]
      exact (add64 _ _).trans (e96 (24 * h))
  · have a1 := key _ _ ok.1.1 hl1
    have hc := hl1.2.1.1
    change (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (96 * (h / 4))) ((Sym.bin .add .W64 (.lit 96) (.var 26)).eval env)) = true at hc
    rw [test] at hc
    have hne : i + 1 ≠ h / 4 := by simpa using hc
    have bk := four_back
    simp only [fourBack, Bool.and_eq_true, decide_eq_true_eq] at bk
    obtain ⟨⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩ := bk
    exact ⟨by omega, hl1.2.2, a1, tmpl_reg hl1 r2, tmpl_reg hl1 r3, tmpl_reg hl1 r1, tmpl_reg hl1 r5, tmpl_reg hl1 r4, (tmpl_reg hl1 r6).trans e9⟩
  · have a1 := key _ _ ok.1.2 hl1
    have hc := hl1.2.1.2.1
    change (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (96 * (h / 4))) ((Sym.bin .add .W64 (.lit 96) (.var 26)).eval env)) = false at hc
    rw [test] at hc
    have hne : i + 1 = h / 4 := by simpa using hc
    have hc2 := hl1.2.1.1
    change (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 h) (BitVec.ofNat 64 (h / 4 * 4))) = true at hc2
    rw [test2] at hc2
    have hne2 : h ≠ h / 4 * 4 := by simpa using hc2
    have bk := four_pair
    simp only [fourPair, Bool.and_eq_true, decide_eq_true_eq] at bk
    obtain ⟨⟨r1, r2⟩, r3⟩ := bk
    refine ⟨by omega, hl1.2.2, by rw [show 3 * (h / 4 * 4) = 12 * (i + 1) by omega]; exact a1, (tmpl_reg hl1 r2).trans ?_, (tmpl_reg hl1 r3).trans (times24 h).1, (tmpl_reg hl1 r1).trans ?_⟩
    · show BinOp.add.apply .W64 (BitVec.ofNat 64 16) (BinOp.add.apply .W64 p (BinOp.mul.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 (h / 4 * 4)) (BinOp.mul.apply .W64 (BitVec.ofNat 64 (h / 4 * 4)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8))) = _
      rw [(times24 _).2, add64, add64, BitVec.add_comm]
      exact off2 _ _
    · show BinOp.sub.apply .W64 (BitVec.ofNat 64 h) (BitVec.ofNat 64 (h / 4 * 4)) = _
      rw [sub64]
      apply BitVec.eq_of_toNat_eq
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [ofNat_word (by omega), ofNat_word (by omega)]; omega), ofNat_word (by omega), ofNat_word (by omega), ofNat_word (by omega)]
  · have a1 := key _ _ ok.2 hl1
    have hc := hl1.2.1.2.1
    change (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (96 * (h / 4))) ((Sym.bin .add .W64 (.lit 96) (.var 26)).eval env)) = false at hc
    rw [test] at hc
    have hne : i + 1 = h / 4 := by simpa using hc
    have hc2 := hl1.2.1.1
    change (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 h) (BitVec.ofNat 64 (h / 4 * 4))) = false at hc2
    rw [test2] at hc2
    have hne2 : h = h / 4 * 4 := by simpa using hc2
    exact ⟨hl1.2.2, by rw [show 3 * h = 12 * (i + 1) by omega]; exact a1⟩

/-- **The sums by vectors, and those left.** -/
theorem fours (H : HomeC c) (hp : Placed tableCode k) (B : Blk own bs p cap h) {i : Nat} (hh : h < 2 ^ 56) (P : Fours c k σ' lines own bs p xs h i m1 st) :
    Eventually (step1 Host.exe) (Sums2 c k σ' lines own bs p xs h m1) st :=
  (loop_down (Inv := fun n st ↦ ∃ t, n = h / 4 - t ∧ Fours c k σ' lines own bs p xs h t m1 st) (Q := fun st' ↦ Pairs c k σ' lines own bs p xs h (h / 4 * 4) m1 st' ∨ Sums2 c k σ' lines own bs p xs h m1 st')
    (fun n st ⟨t, hn, P⟩ ↦ (four H hp B hh P).mono fun _ hx ↦ hx.imp (fun P' ↦ ⟨h / 4 - (t + 1), by have := P.lt; omega, t + 1, rfl, P'⟩) id) (h / 4 - i) st ⟨i, rfl, P⟩).bind fun _ hx ↦
      hx.elim (fun P ↦ pairs H hp B hh P) fun hx ↦ .done _ hx

/-! ## The whole part -/

/-- **The code halves the weights `xs`**, in the block of `cap` elements at `p`. -/
public theorem shrink {m : MachineData} (H : HomeC c) (hp : Placed tableCode k) (hk : KeptC c (depth c.m0) σ' lines own m) (hbp : reg m .rbp = rspOf c.m0 - 8#64) (hn : FW c m 1296 xs.length) (hpt : FW c m 1288 p.toNat)
    (h536 : FW c m 536 (reg m .r11).toNat) (hes : BytesAt m.dmem p (xs.flatMap E.toBytes)) (hcap : xs.length ≤ cap) (hmem : 0 < cap → (p, 24 * cap) ∈ own) (hsub : ∀ x ∈ bs, x ∈ own) (hnot : 0 < cap → (p, 24 * cap) ∉ bs)
    (hlen : xs.length < 2 ^ 56) : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2963) ∧ Shrunk c σ' lines own bs p xs m st'.data) ⟨m, Host.addrOf (k + 2931)⟩ := by
  let h := xs.length / 2
  let vs : List (BitVec 64) := [reg m .r15, reg m .r11, BitVec.ofNat 64 xs.length, p, 0, 0, 0, 0, 0, 0, 0] ++ (List.range 8).map (fun j ↦ lane64 (m.zmms.get512 .mm0) j) ++ (List.range 8).map fun j ↦ lane64 (m.zmms.get512 .mm1) j
  let env := sumT.envAt k (gh c vs) m
  have hrs : sumT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  obtain ⟨m1, m2⟩ := min_eval (env := env) (n := xs.length) (by omega) rfl
  have ok := sum_ok
  simp only [Bool.and_eq_true] at ok
  have half0 : Half p xs h 0 m.dmem := fun w hw ↦ by
    have hw : w < 3 * (xs.length / 2) := hw
    refine ⟨by rw [ite_eq_right (Nat.not_lt_zero _)]; exact es_words hes (by omega), ?_⟩
    have := es_words hes (w := 3 * h + w) (by show 3 * (xs.length / 2) + w < _; omega)
    rwa [show 8 * (3 * h + w) = 24 * h + 8 * w by omega] at this
  -- After the first walk.
  have key : ∀ (lf : Leaf) (st' : MachineState), sumOk lf.S = true → lf.Holds env k st' → KeptC c (depth c.m0) σ' lines own st'.data → Stay c [(384, 400), (480, 496)] own m st'.data →
      Core c σ' lines own bs p xs h 0 st'.data st'.data ∧ reg st'.data .r11 = reg m .r11 ∧ reg st'.data .r15 = reg m .r15 ∧ FW c st'.data 536 (reg m .r11).toNat ∧
        (∀ st2 : MachineState, Sums2 c k σ' lines own bs p xs h st'.data st2 → st2.pc = Host.addrOf (k + 2963) ∧ Shrunk c σ' lines own bs p xs m st2.data) := fun lf st' ok hl k1 s1 ↦ by
    simp only [sumOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, w0⟩, w1⟩, w2⟩, w3⟩ := ok
    have e15 : reg st'.data .r15 = reg m .r15 := hl.1.regs _ _ o2
    have e11 : reg st'.data .r11 = reg m .r11 := hl.1.regs _ _ o3
    have hH : Half p xs h 0 st'.data.dmem := fun w hw ↦ by
      have hw : w < 3 * (xs.length / 2) := hw
      have hb := hmem (by omega)
      have hS := s1.blocks.same hb le_rfl
      exact ⟨word_same (half0 w hw).1 (hS.part _ _ (by simp only; omega)), word_same (half0 w hw).2 (hS.part _ _ (by show 24 * (xs.length / 2) + 8 * w + 8 ≤ _; omega))⟩
    refine ⟨⟨k1, StayW.refl.more fun _ hr ↦ absurd hr List.not_mem_nil, s1.rbp.trans hbp, (hl.1.regs _ _ o4).trans m1, rfl, rfl, hH⟩, e11, e15, s1.word (os := [536]) (by decide) (by decide) h536, fun st2 ⟨hpc, C⟩ ↦ ⟨hpc, ?_⟩⟩
    have cl : ∀ {o : Nat} {v : Nat}, o ∈ [384, 392, 480, 488] → FW c st'.data o v → FW c st2.data o v := fun ho hv ↦ C.stay.word (os := [384, 392, 480, 488]) (by decide) ho hv
    refine ⟨C.kept, ((s1.sub hsub).trans C.stay fun _ h ↦ h).more fun r hr ↦ ?_, C.rax, C.r11.trans e11, C.r15.trans e15, fun j hj ↦ ?_, fun j hj ↦ ?_, C.half⟩
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact .head _
        · exact .tail _ (.head _)
      · exact List.mem_of_mem_drop hr
    · interval_cases j
      · exact cl (o := 480) (by decide) (tmpl_word (k := k) (st := ⟨m, Host.addrOf (k + 2931)⟩) H hrs hl w0)
      · exact cl (o := 488) (by decide) (tmpl_word (k := k) (st := ⟨m, Host.addrOf (k + 2931)⟩) H hrs hl w1)
    · interval_cases j
      · exact cl (o := 384) (by decide) (tmpl_word (k := k) (st := ⟨m, Host.addrOf (k + 2931)⟩) H hrs hl w2)
      · exact cl (o := 392) (by decide) (tmpl_word (k := k) (st := ⟨m, Host.addrOf (k + 2931)⟩) H hrs hl w3)
  have e0 : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (minS.eval env) (minS.eval env)) (BitVec.ofNat 64 0) = decide (h = 0) := by
    rw [zero64, m2]
    exact decide_eq_decide.mpr (ofNat_inj (a := xs.length / 2) (b := 0) (by omega) (by decide))
  have e20 : CmpOp.ult.apply .W64 (minS.eval env) (BitVec.ofNat 64 20) = decide (h < 20) := by
    rw [ult64, m2, ofNat_word (by omega)]
    rfl
  have B : 0 < h → Blk own bs p cap h := fun h0 ↦ by
    have h0 : 0 < xs.length / 2 := h0
    exact ⟨hmem (by omega), hsub, hnot (by omega), by show 48 * (xs.length / 2) ≤ _; omega⟩
  have hh : h < 2 ^ 56 := by show xs.length / 2 < _; omega
  have o16 : BinOp.add.apply .W64 (BitVec.ofNat 64 16) p = off p (24 * 0 + 16) := (add64 _ _).trans (BitVec.add_comm _ _)
  refine table_walk (st := ⟨m, _⟩) H hk hbp hp wSum hrs trivial trivial rfl rfl ⟨rfl, rfl, trivial⟩ ⟨frame_in H hrs (.ofNat hn), frame_in H hrs (.of hpt rfl), trivial⟩ trivial trivial (fun q hq ↦ ?_) (bs := [(480, 16), (384, 16)]) rfl (by decide)
    ⟨trivial, trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, _, depth c.m0, (by have := ok.1.1; simp only [sumOk, Bool.and_eq_true] at this; exact this.1.1.1.1.1.1.1), by omega, fun st1 hl1 _ k1 s1 ↦ ?_⟩,
      ⟨8, _, depth c.m0, (by have := ok.1.2; simp only [sumOk, Bool.and_eq_true] at this; exact this.1.1.1.1.1.1.1), by omega, fun st1 hl1 _ k1 s1 ↦ ?_⟩,
      ⟨8, _, depth c.m0, (by have := ok.2; simp only [sumOk, Bool.and_eq_true] at this; exact this.1.1.1.1.1.1.1), by omega, fun st1 hl1 _ k1 s1 ↦ ?_⟩, trivial⟩
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact lanes_any _ fun j hj ↦ by interval_cases j <;> rfl
    · rw [List.mem_singleton.mp hq]
      exact lanes_any _ fun j hj ↦ by interval_cases j <;> rfl
  -- Nothing to add.
  · obtain ⟨C, -, -, -, fin⟩ := key _ _ ok.1.1 hl1 k1 s1
    have hc : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (minS.eval env) (minS.eval env)) (BitVec.ofNat 64 0) = true := hl1.2.1.1
    rw [e0] at hc
    have h0 : h = 0 := of_decide_eq_true hc
    exact .done _ (fin st1 ⟨hl1.2.2, by rw [show 3 * h = 0 by omega]; exact C⟩)
  -- Twenty pairs or more.
  · obtain ⟨C, e11, e15, w536, fin⟩ := key _ _ ok.1.2 hl1 k1 s1
    have hc : (!CmpOp.ult.apply .W64 (minS.eval env) (BitVec.ofNat 64 20)) = true := hl1.2.1.1
    rw [e20] at hc
    have h20 : ¬ h < 20 := by simpa using hc
    have hB := B (by omega)
    let vs2 : List (BitVec 64) := [reg st1.data .r15, reg st1.data .r11, 0, p, 0, BitVec.ofNat 64 h, BitVec.ofNat 64 h]
    have hrs2 : manyT.regions (gh c vs2) = frameReg c.m0 :: [] := rfl
    have rx : decide (wSum.S1.reg .rdx = some (.var 22)) && decide (wSum.S1.reg .rcx = some minS) = true := by decide +kernel
    simp only [Bool.and_eq_true, decide_eq_true_eq] at rx
    have hcx : reg st1.data .rcx = BitVec.ofNat 64 h := (tmpl_reg hl1 rx.2).trans m2
    obtain ⟨lv, many_w, many_ok⟩ := many_run
    refine Eventually.bind (p := Sums2 c k σ' lines own bs p xs h st1.data) ?_ fun st2 hx ↦ .done _ (fin st2 hx)
    refine table_walk H k1 (s1.rbp.trans hbp) hp many_w hrs2 trivial trivial hl1.2.2 rfl ⟨rfl, rfl, tmpl_reg hl1 rx.1, C.rax, hcx, trivial⟩ ⟨frame_in H hrs2 (.of w536 (congrArg BitVec.toNat e11)), trivial⟩ trivial trivial (fun _ h ↦ by cases h)
      (bs := []) rfl rfl (allOf_of_forall fun lf hlf ↦ ?_) (Reaches.refl _) (allOf_of_forall fun lf hlf ↦ ?_)
    all_goals
      have om := List.all_eq_true.mp many_ok lf hlf
      simp only [manyOk, Bool.and_eq_true, decide_eq_true_eq] at om
      obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := om
    · split at a6
      · rename_i e; rw [e]; trivial
      · rename_i e; rw [e]; trivial
      · cases a6
    refine ⟨8, shrinkL.drop 2, depth c.m0, a1, by omega, fun st2 hl2 _ k2 s2 ↦ ?_⟩
    have hT : Half p xs h 0 st2.data.dmem := fun w hw ↦ by
      have hS := s2.blocks.same hB.mem le_rfl
      have hcp := hB.cap
      exact ⟨word_same (C.half w hw).1 (hS.part _ _ (by simp only; omega)), word_same (C.half w hw).2 (hS.part _ _ (by simp only; omega))⟩
    have C2 : Core c σ' lines own bs p xs h 0 st1.data st2.data := ⟨k2, s2.sub hsub, s1.rbp.trans hbp, tmpl_reg hl2 a4, tmpl_reg hl2 a3, tmpl_reg hl2 a2, hT⟩
    split at a6
    · rename_i e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at a6
      have hpc : st2.pc = Host.addrOf (k + 2954) := by have := hl2.2.2; rw [e] at this; exact this
      exact pairs H hp hB hh (t := 0) ⟨by omega, hpc, C2, (tmpl_reg hl2 a6.1).trans o16, (tmpl_reg hl2 a6.2).trans (times24 h).1, tmpl_reg hl2 a5⟩
    · rename_i e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at a6
      obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := a6
      have hpc : st2.pc = Host.addrOf (k + 5038) := by have := hl2.2.2; rw [e] at this; exact this
      have mask8 : BitVec.ofNat 64 288230376151711740 &&& BitVec.ofNat 64 h = BitVec.ofNat 64 (h / 4 * 4) := by
        rw [BitVec.and_comm]
        apply BitVec.eq_of_toNat_eq
        rw [and_mask (a := 2) (b := 58) (by decide) (by decide) (by rw [ofNat_word (by omega)]; omega), ofNat_word (by omega), ofNat_word (by omega)]
        rfl
      have mask32 : BitVec.ofNat 64 h * BitVec.ofNat 64 8 &&& BitVec.ofNat 64 18446744073709551584 = BitVec.ofNat 64 (32 * (h / 4)) := by
        rw [← BitVec.ofNat_mul]
        apply BitVec.eq_of_toNat_eq
        rw [and_mask (a := 5) (b := 64) (by decide) (by decide) (BitVec.isLt _), ofNat_word (by omega), ofNat_word (by omega)]
        omega
      refine fours H hp hB hh (i := 0) ⟨by omega, hpc, C2, tmpl_reg hl2 b1, (tmpl_reg hl2 b2).trans ?_, tmpl_reg hl2 a5, (tmpl_reg hl2 b5).trans ?_, (tmpl_reg hl2 b3).trans ?_, tmpl_reg hl2 b4⟩
      · exact (add64 _ _).trans (congrArg (p + ·) (times24 h).2)
      · exact (and64 _ _).trans mask8
      · show BinOp.add.apply .W64 (BinOp.and.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 h) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 18446744073709551584))
          (BinOp.mul.apply .W64 (BinOp.and.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 h) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 18446744073709551584)) (BitVec.ofNat 64 2)) = _
        rw [mul64, and64, mask32, mul64, add64, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
        exact congrArg _ (by omega)
    · cases a6
  -- Fewer.
  · obtain ⟨C, -, -, -, fin⟩ := key _ _ ok.2 hl1 k1 s1
    have hc : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (minS.eval env) (minS.eval env)) (BitVec.ofNat 64 0) = false := hl1.2.1.2.1
    rw [e0] at hc
    have h0 : ¬ h = 0 := of_decide_eq_false hc
    have rx : (decide (wSum.S2.reg .rdx = some (.bin .add .W64 (.lit 16) (.var 22))) && decide (wSum.S2.reg .rcx = some minS) &&
      decide (wSum.S2.reg .rsi = some (.bin .add .W64 (.bin .mul .W64 (.bin .shr .W64 (.var 21) (.lit 1)) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.bin .shr .W64 (.var 21) (.lit 1)) (.lit 8)) (.lit 2))))) = true := by decide +kernel
    simp only [Bool.and_eq_true, decide_eq_true_eq] at rx
    obtain ⟨⟨r1, r2⟩, r3⟩ := rx
    refine (pairs H hp (B (by omega)) hh (t := 0) ⟨by omega, hl1.2.2, C, (tmpl_reg hl1 r1).trans o16, (tmpl_reg hl1 r3).trans ?_, (tmpl_reg hl1 r2).trans m2⟩).mono fun st2 hx ↦ fin st2 hx
    refine Eq.trans ?_ (times24 h).1
    exact congrArg (fun x ↦ BinOp.add.apply .W64 (BinOp.mul.apply .W64 x (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 x (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2))) m1

omit [Host] in
/-- **The halved weights are the model's.** -/
public theorem half_es {d : DataMem} {eqr : Array E} (hw : NoWrap p (24 * eqr.toList.length)) (hH : Half p eqr.toList (eqr.toList.length / 2) (3 * (eqr.toList.length / 2)) d) :
    Statement.Bus.EsAt d p (shrinkEqHigh eqr).toList := by
  have hl : (shrinkEqHigh eqr).toList.length = eqr.toList.length / 2 := by simp [shrinkEqHigh]
  have hg : ∀ i < eqr.toList.length / 2, (shrinkEqHigh eqr).toList.getD i 0 = eqr.toList.getD i 0 + eqr.toList.getD (i + eqr.toList.length / 2) 0 := fun i hi ↦ by
    have hi' : i < eqr.size / 2 := by rwa [Array.length_toList] at hi
    simp [shrinkEqHigh, List.getD_eq_getElem?_getD, hi']
  refine ⟨by unfold NoWrap at hw ⊢; omega, es_of_words fun w hw ↦ ?_⟩
  rw [hl] at hw
  have := (hH w hw).1
  rw [ite_eq_left hw] at this
  have e : limbW (shrinkEqHigh eqr).toList w = limbW eqr.toList w ^^^ limbW eqr.toList (3 * (eqr.toList.length / 2) + w) := by
    obtain ⟨a0, a1, a2⟩ := limbs_add (eqr.toList.getD (w / 3) 0) (eqr.toList.getD (w / 3 + eqr.toList.length / 2) 0)
    unfold limbW
    rw [hg _ (by omega), show (3 * (eqr.toList.length / 2) + w) % 3 = w % 3 by omega, show (3 * (eqr.toList.length / 2) + w) / 3 = w / 3 + eqr.toList.length / 2 by omega]
    rcases (by omega : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2) with e | e | e <;> simp only [e]
    exacts [a0, a1, a2]
  rwa [e]

#guard_axioms shrink
#guard_axioms half_es

end

end ProverAsm.Bus.X64.Table.Prove.Mix
