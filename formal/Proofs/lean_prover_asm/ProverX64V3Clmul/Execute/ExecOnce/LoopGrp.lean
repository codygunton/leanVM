module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopProbe
public import ProverX64V3Clmul.Execute.ExecOnce.LoopFind
import ProverX64V3Clmul.Execute.ExecOnce.LoopKit
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): a group of the lookup's probe (525)

- `hitS_testBit`, `empS_zero`: the group's masks (`vpcmpeqb`, `vpmovmskb`) on the table's bytes;
- `p525_step`: a group with matches, to them (537); without a match, to the miss (612) at an `EMPTY` byte, the name then
  not in the map, else to the next group.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Pool.Fixups (byteV movmsk_cmpeq_getLsbD movmsk_cmpeq_lt low32_eq_zero rep8bv_byte)
open ProverX64V3Clmul.Pool.Fixups (toNat_ofNat_toNat)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (strFoldHash)

@[expose] public section

/-- **At the matches left in group `n`** (537): the bits of `m` (ghost 125), the group's position (126) and its bytes
(133 and 134), the other ghosts the probe's. -/
structure MatchG (g1 : Nat → BitVec 64) (e p : BitVec 64) (s : String) (v : Nat) (ctrl : BitVec 64)
    (t : HashTable.RawTable String Nat) (n m : Nat) (g : Nat → BitVec 64) : Prop where
  pr : ProbeG g1 e p s v ctrl t n g
  base : g 124 = ctrl + BitVec.ofNat 64 (t.probeAt (strFoldHash s) n)
  bits : g 125 = BitVec.ofNat 64 m
  at_ : g 126 = BitVec.ofNat 64 (t.probeAt (strFoldHash s) n)
  grp : ∀ j < 16, (g (133 + j / 8)).toNat / 2 ^ (8 * (j % 8)) % 256 = (grpB t s n j).toNat
  lt : m < 2 ^ 16
  ne : m ≠ 0

def σNx : List (Nat × Sym) :=
  [(97, .bin .add .W64 (.lit 16) (.bin .add .W64 (.var 98) (.bin .and .W64 (.var 97) (.var 63)))),
    (98, .bin .add .W64 (.lit 16) (.var 98)),
    (124, .bin .add .W64 (.var 62) (.bin .and .W64
      (.bin .add .W64 (.lit 16) (.bin .add .W64 (.var 98) (.bin .and .W64 (.var 97) (.var 63)))) (.var 63)))]

def σMt : List (Nat × Sym) :=
  [(125, hitS), (126, .bin .and .W64 (.var 97) (.var 63)), (133, .load 12 0 8), (134, .load 12 8 8)]

end

public section

theorem ok_G : edgeOk2 [] p525 c612 12 wk525.S0 lim0 = true ∧ edgeOk2 σNx p525 p525 12 wk525.S1 lim0 = true ∧
    edgeOk2 σMt p525 b537 12 wk525.S2 lim0 = true := ok_p525F

section
variable [Kraken.Labels] {E : Env} {t : HashTable.RawTable String Nat} {s : String} {n : Nat}

/-- A ghost `σ` gives, its value never unfolded. -/
theorem gOf_at {σ : List (Nat × Sym)} {j : Nat} {x : Sym} (h : σ.lookup j = some x) : gOf σ E j = x.eval E := by
  simp only [gOf, sv, h, Option.getD_some]

theorem hitS_lt : (hitS.eval E).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _

theorem empS_lt : (empS.eval E).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _

theorem zeroS_eval {M : Sym} (h : (M.eval E).toNat < 2 ^ 16) :
    (zeroS M).eval E = decide ((M.eval E).toNat = 0) := by
  simp only [zeroS, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, BitVec.and_self]
  rw [show low .W32 (ext .W32 (low .W32 (M.eval E))) = low .W32 (M.eval E) by simp [low, ext],
    show low .W32 (BitVec.ofNat 64 0) = 0 from rfl, low32_eq_zero h]

omit [Kraken.Labels] in
/-- Bytes compared as numbers; on any two, so that nothing is computed. -/
theorem dec_byte (a b : UInt8) : decide (a.toNat = b.toNat) = decide (a = b) := decide_eq_decide.mpr UInt8.toNat_inj

/-- XMM1's bytes are the hash's `h2`. -/
theorem h2Lanes_byte {h q : Nat} (hh : h < 2 ^ 64) (h99 : E.vars 99 = BitVec.ofNat 64 h) (hq : q < 16) :
    byteV E h2Lanes q = (HashTable.h2 h).toNat := by
  have hl : vlaneAt h2Lanes (q / 8) = rep8 (mkUn .trunc .W8 (.un .trunc .W32 h2S)) := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h' | h' <;> rw [h'] <;> decide +kernel
  have hs : (h2S.eval E).toNat = h / 2 ^ 57 := by
    show (BinOp.apply .shr .W64 (E.vars 99) (BitVec.ofNat 64 57)).toNat = _
    rw [h99]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 57) = 57 from rfl]
    refine (BitVec.toNat_ushiftRight (BitVec.ofNat 64 h) 57).trans ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh, Nat.shiftRight_eq_div_pow]
  have hlt : h / 2 ^ 57 < 2 ^ 7 := Nat.div_lt_of_lt_mul (by omega)
  have ht : ((Sym.un .trunc .W32 h2S).eval E).toNat = h / 2 ^ 57 := by
    show (UnOp.apply .trunc .W32 (h2S.eval E)).toNat = _
    simp only [UnOp.apply, toNat_ext, toNat_low, Width.bits]
    rw [hs]
    omega
  unfold byteV
  rw [hl, eval_rep8, rep8bv_byte _ (Nat.mod_lt _ (by decide)), toNat_low, ht]
  -- a number from here on: the kernel must not divide the hash
  unfold HashTable.h2
  generalize h / 2 ^ 57 = y
  exact (UInt8.toNat_ofNat' (n := y)).symm

theorem grp12_byte {a : BitVec 64} {d : DataMem} {q : Nat} {b : UInt8} (hb : E.base 12 = a) (hd : E.mem0 = d)
    (h : d.get? (a + BitVec.ofNat 64 q) = some b) (hq : q < 16) : byteV E grp12 q = b.toNat := by
  refine (byteV_grpL (env := E) 12 hq).trans ?_
  rw [hb, hd, h]
  rfl

/-- **The mask of the group's `h2` bytes.** -/
theorem hitS_testBit (hg : ∀ j < 16, byteV E grp12 j = (grpB t s n j).toNat)
    (h99 : E.vars 99 = BitVec.ofNat 64 (strFoldHash s)) (i : Nat) :
    (hitS.eval E).toNat.testBit i = (decide (i < 16) && decide (grpB t s n i = HashTable.h2 (strFoldHash s))) := by
  rw [← BitVec.getLsbD, hitS, movmsk_cmpeq_getLsbD]
  by_cases hi : i < 16
  · rw [hg i hi, h2Lanes_byte (strFoldHash_lt s) h99 hi, dec_byte]
  · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]

/-- **The mask of the group's `EMPTY` bytes** is zero exactly when there is none. -/
theorem empS_zero (hg : ∀ j < 16, byteV E grp12 j = (grpB t s n j).toNat) :
    (empS.eval E).toNat = 0 ↔ ∀ j < 16, grpB t s n j ≠ HashTable.ctrlEmpty := by
  have hbit : ∀ i < 16, (empS.eval E).toNat.testBit i = decide (grpB t s n i = HashTable.ctrlEmpty) := fun i hi ↦ by
    rw [← BitVec.getLsbD, empS, movmsk_cmpeq_getLsbD, decide_eq_true hi, Bool.true_and, hg i hi,
      show byteV E (mkLanes 2 fun _ ↦ .lit 18446744073709551615) i = 0xFF from byteV_onesL hi]
    exact dec_byte _ HashTable.ctrlEmpty
  constructor
  · intro h j hj he
    have := hbit j hj
    rw [h, Nat.zero_testBit, decide_eq_true he] at this
    cases this
  · intro h
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.zero_testBit]
    by_cases hi : i < 16
    · rw [hbit i hi, decide_eq_false (h i hi)]
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (movmsk_cmpeq_lt _ _)
        (Nat.pow_le_pow_right (by decide) (by omega)))

end

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop}
  {g0 g g1 : Nat → BitVec 64} {st : MachineState} {ctrl : BitVec 64} {t : HashTable.RawTable String Nat}
  {tm : String → Option Nat} {e p : BitVec 64} {s : String} {v n : Nat}

/-- **525's step**, group `n` of the probe: to its matches (537), to the miss (612), or to the next group. -/
theorem p525_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hM : HeldM c bl M)
    (hT : TabIn bl M ctrl t tm) (hG : ProbeG g1 e p s v ctrl t n g) (hS : Seen t s n)
    (hA : AtD k c D p525 (PAft c g0 bl M) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (tm s = none ∧ ∃ g', ProbeG g1 e p s v ctrl t n g' ∧ AtD k c D c612 (PAft c g0 bl M) g' st') ∨
      (Seen t s (n + 1) ∧ ∃ g', ProbeG g1 e p s v ctrl t (n + 1) g' ∧
        AtD k c D p525 (PAft c g0 bl M) g' st') ∨
      ∃ m g', Left t s n m ∧ MatchG g1 e p s v ctrl t n m g' ∧ AtD k c D b537 (PAft c g0 bl M) g' st') st := by
  have hP : PAft c g0 bl M g st.data := hA.p
  obtain ⟨k0, k1, k2⟩ := ok_G
  have hq := probeAt_le t (strFoldHash s) n
  -- the group's window
  have hreg : (p525.envAt k g st.data).base 12 = g 124 :=
    Env.base_eq (show (p525.envAt k g st.data).regions[12]? = some (g 124, 16) from rfl)
  have hbase : g 124 = ctrl + BitVec.ofNat 64 (t.probeAt (strFoldHash s) n) := by
    have h := hA.m.aliases (.bin .add .W64 (.var 62) (.bin .and .W64 (.var 97) (.var 63))) 12 0 (by decide +kernel)
    have h' : BinOp.apply .add .W64 (g 62) (BinOp.apply .and .W64 (g 97) (g 63)) = g 124 :=
      h.trans ((congrArg (· + BitVec.ofInt 64 0) hreg).trans (BitVec.add_zero _))
    simp only [BinOp.apply, low_W64, ext_W64] at h'
    rw [← h', hG.pos, hG.ctrl]
  have hb12 := hreg.trans hbase
  have hbytes : ∀ j < 16, byteV (p525.envAt k g st.data) grp12 j = (grpB t s n j).toNat := fun j hj ↦
    grp12_byte hb12 rfl (by
      rw [addr_add]
      exact hT.bytes _ hP.mem _ (by unfold HashTable.ctrlLen; omega)) hj
  have h99 : (p525.envAt k g st.data).vars 99 = BitVec.ofNat 64 (strFoldHash s) := hG.hash
  have hhit := hitS_testBit (E := p525.envAt k g st.data) hbytes h99
  have hemp := empS_zero (E := p525.envAt k g st.data) hbytes
  have hzh := zeroS_eval (E := p525.envAt k g st.data) (M := hitS) hitS_lt
  have hze := zeroS_eval (E := p525.envAt k g st.data) (M := empS) empS_lt
  have hL := Left.start hhit
  have hnot : (SBool.not (zeroS empS)).eval (p525.envAt k g st.data) =
      !decide ((empS.eval (p525.envAt k g st.data)).toNat = 0) := congrArg (!·) hze
  refine At2.walk hp hA wk525C ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- an `EMPTY` byte and no match: not in the map
    have h0 : (hitS.eval (p525.envAt k g st.data)).toNat = 0 := of_decide_eq_true (hzh.symm.trans hc.2.1)
    rw [h0] at hL
    have h1 : (empS.eval (p525.envAt k g st.data)).toNat ≠ 0 := fun h ↦ by
      have := hnot.symm.trans hc.1
      rw [h] at this
      exact absurd this (by decide)
    have hmiss : tm s = none := by
      by_contra hne
      exact h1 (hemp.mpr fun j hj hje ↦ hne (hS.miss hT.rep (hL.none hT.rep) hj hje))
    have hB := edge_D he (A := p525) (B := c612) (mA := [(124, 16)]) (mB := []) rfl rfl rfl rfl rfl rfl
      (σ := []) (by decide) k0 hA hP hM hm hpc (fun _ _ ↦ fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    have hg0 : gOf [] (p525.envAt k g st.data) = g := funext fun _ ↦ rfl
    rw [hg0] at hB
    exact .done _ (.inl ⟨hmiss, g, hG, hB⟩)
  · -- no match, no `EMPTY` byte: the next group
    have h0 : (hitS.eval (p525.envAt k g st.data)).toNat = 0 := of_decide_eq_true (hzh.symm.trans hc.2.1)
    rw [h0] at hL
    have h1 : (empS.eval (p525.envAt k g st.data)).toNat = 0 := by
      have := hnot.symm.trans hc.1
      simpa using this
    have hS' := hS.next (hL.none hT.rep) (hemp.mp h1)
    have hx : (Sym.bin .add .W64 (.lit 16) (.bin .add .W64 (.var 98) (.bin .and .W64 (.var 97) (.var 63)))).eval
        (p525.envAt k g st.data) = BitVec.ofNat 64 (t.probeAt (strFoldHash s) n + 16 * n + 16) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BinOp.apply .add .W64 (g 98)
        (BinOp.apply .and .W64 (g 97) (g 63))) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hG.pos, hG.stride, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact congrArg _ (by omega)
    have hpos : BitVec.ofNat 64 (t.probeAt (strFoldHash s) n + 16 * n + 16) &&& BitVec.ofNat 64 t.mask =
        BitVec.ofNat 64 (t.probeAt (strFoldHash s) (n + 1)) := and_ofNat _ _
    have h124 : gOf σNx (p525.envAt k g st.data) 124 =
        ctrl + BitVec.ofNat 64 (t.probeAt (strFoldHash s) (n + 1)) := by
      show BinOp.apply .add .W64 (g 62) (BinOp.apply .and .W64 ((Sym.bin .add .W64 (.lit 16) (.bin .add .W64 (.var 98)
        (.bin .and .W64 (.var 97) (.var 63)))).eval (p525.envAt k g st.data)) (g 63)) = _
      rw [hx, hG.ctrl, hG.mask]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hpos]
    have hB := edge_D he (A := p525) (B := p525) (mA := [(124, 16)]) (mB := [(124, 16)]) rfl rfl rfl rfl rfl rfl
      (σ := σNx) (by decide) k1 hA hP hM hm hpc
      (fun hL _ ↦ by
        obtain ⟨σ', hrt⟩ := hL.rt
        obtain ⟨w1, w2, w3⟩ := group_win hrt hT (probeAt_le t (strFoldHash s) (n + 1))
        rw [← h124] at w1 w2 w3
        exact fresh_blk he hl (A := p525) (more := [(124, 16)]) rfl rfl hA (w := 124) rfl rfl (rs2_gOf (by decide))
          (by decide) w1 w2 w3)
      (fun q hq ↦ by
        simp only [p525, both, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact (BitVec.add_zero _).symm
        · refine Eq.trans ?_ (BitVec.add_zero _).symm
          show BinOp.apply .add .W64 (BinOp.apply .and .W64 (gOf σNx (p525.envAt k g st.data) 97) (g 63)) (g 62) =
            BinOp.apply .add .W64 (g 62) (BinOp.apply .and .W64 (gOf σNx (p525.envAt k g st.data) 97) (g 63))
          generalize BinOp.apply .and .W64 (gOf σNx (p525.envAt k g st.data) 97) (g 63) = y
          simp only [BinOp.apply, low_W64, ext_W64]
          exact BitVec.add_comm _ _)
    have hg : HshG g1 e p s.utf8ByteSize (gOf σNx (p525.envAt k g st.data)) :=
      { keep := fun j hj ↦ (gOf_below (n := 97) (by decide) (by omega)).trans (hG.gh.keep j hj)
        fin := (gOf_off rfl).trans hG.gh.fin
        ent := (gOf_off rfl).trans hG.gh.ent
        len := (gOf_off rfl).trans hG.gh.len
        ptr := (gOf_off rfl).trans hG.gh.ptr }
    have hG' : ProbeG g1 e p s v ctrl t (n + 1) (gOf σNx (p525.envAt k g st.data)) :=
      { gh := hg
        ctrl := (gOf_off rfl).trans hG.ctrl
        mask := (gOf_off rfl).trans hG.mask
        hash := (gOf_off rfl).trans hG.hash
        pos := by
          show (Sym.bin .add .W64 (.lit 16) (.bin .add .W64 (.var 98) (.bin .and .W64 (.var 97) (.var 63)))).eval
            (p525.envAt k g st.data) &&& g 63 = _
          rw [hx, hG.mask, hpos]
        stride := by
          show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 98) = _
          rw [hG.stride]
          simp only [BinOp.apply, low_W64, ext_W64]
          rw [← BitVec.ofNat_add]
          exact congrArg _ (by omega)
        next := (gOf_off rfl).trans hG.next
        cnt := (gOf_off rfl).trans hG.cnt }
    exact .done _ (.inr (.inl ⟨hS', _, hG', hB⟩))
  · -- matches
    have h0 : (hitS.eval (p525.envAt k g st.data)).toNat ≠ 0 := of_decide_eq_false (hzh.symm.trans hc.1)
    have hg : HshG g1 e p s.utf8ByteSize (gOf σMt (p525.envAt k g st.data)) :=
      { keep := fun j hj ↦ (gOf_below (n := 125) (by decide) (by omega)).trans (hG.gh.keep j hj)
        fin := (gOf_off rfl).trans hG.gh.fin
        ent := (gOf_off rfl).trans hG.gh.ent
        len := (gOf_off rfl).trans hG.gh.len
        ptr := (gOf_off rfl).trans hG.gh.ptr }
    have hG' : ProbeG g1 e p s v ctrl t n (gOf σMt (p525.envAt k g st.data)) :=
      { gh := hg
        ctrl := (gOf_off rfl).trans hG.ctrl
        mask := (gOf_off rfl).trans hG.mask
        hash := (gOf_off rfl).trans hG.hash
        pos := hG.pos
        stride := (gOf_off rfl).trans hG.stride
        next := (gOf_off rfl).trans hG.next
        cnt := (gOf_off rfl).trans hG.cnt }
    have h126 : gOf σMt (p525.envAt k g st.data) 126 = BitVec.ofNat 64 (t.probeAt (strFoldHash s) n) := by
      show BinOp.apply .and .W64 (g 97) (g 63) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      exact hG.pos
    have hgrp : ∀ j < 16, (gOf σMt (p525.envAt k g st.data) (133 + j / 8)).toNat / 2 ^ (8 * (j % 8)) % 256 =
        (grpB t s n j).toNat := fun j hj ↦ by
      rw [← hbytes j hj]
      unfold byteV
      rcases (by omega : j / 8 = 0 ∨ j / 8 = 1) with h | h
      · rw [h, show gOf σMt (p525.envAt k g st.data) (133 + 0) =
          (Sym.load 12 0 8).eval (p525.envAt k g st.data) from gOf_at rfl, show vlaneAt grp12 0 = .load 12 0 8 from rfl]
      · rw [h, show gOf σMt (p525.envAt k g st.data) (133 + 1) =
          (Sym.load 12 8 8).eval (p525.envAt k g st.data) from gOf_at rfl, show vlaneAt grp12 1 = .load 12 8 8 from rfl]
    have hB := edge_D he (A := p525) (B := b537) (mA := [(124, 16)]) (mB := [(124, 16)]) rfl rfl rfl rfl rfl rfl
      (σ := σMt) (by decide) k2 hA hP hM hm hpc
      (fun hL _ ↦ by
        obtain ⟨σ', hrt⟩ := hL.rt
        obtain ⟨w1, w2, w3⟩ := group_win hrt hT hq
        rw [← hbase] at w1 w2 w3
        exact fresh_blk he hl (A := p525) (more := [(124, 16)]) rfl rfl hA (w := 124) rfl rfl (rs2_gOf (by decide))
          (by decide) w1 w2 w3)
      (fun q hq ↦ by
        have hs : ctrl + BitVec.ofNat 64 (t.probeAt (strFoldHash s) n) = g 124 := hbase.symm
        simp only [b537, both, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · refine Eq.trans ?_ (BitVec.add_zero _).symm
          show BinOp.apply .add .W64 (g 62) (gOf σMt (p525.envAt k g st.data) 126) = g 124
          simp only [BinOp.apply, low_W64, ext_W64]
          rw [h126, hG.ctrl, hs]
        · refine Eq.trans ?_ (BitVec.add_zero _).symm
          show BinOp.apply .add .W64 (gOf σMt (p525.envAt k g st.data) 126) (g 62) = g 124
          simp only [BinOp.apply, low_W64, ext_W64]
          rw [h126, hG.ctrl, BitVec.add_comm, hs])
    have h125 : gOf σMt (p525.envAt k g st.data) 125 = hitS.eval (p525.envAt k g st.data) := gOf_at rfl
    have hlt : (hitS.eval (p525.envAt k g st.data)).toNat < 2 ^ 16 := hitS_lt
    have hof : hitS.eval (p525.envAt k g st.data) =
        BitVec.ofNat 64 (hitS.eval (p525.envAt k g st.data)).toNat := (toNat_ofNat_toNat _).symm
    -- the mask is a number from here on
    generalize (hitS.eval (p525.envAt k g st.data)).toNat = m at hL h0 hlt hof
    exact .done _ (.inr (.inr ⟨m, _, hL,
      { pr := hG'
        base := (gOf_off rfl).trans hbase
        bits := h125.trans hof
        at_ := h126
        grp := hgrp
        lt := hlt
        ne := h0 }, hB⟩))

#guard_axioms p525_step

end

end ProverX64V3Clmul.Execute.ExecOnce
