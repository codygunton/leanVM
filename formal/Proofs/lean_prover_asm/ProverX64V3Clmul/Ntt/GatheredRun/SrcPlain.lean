module

public import ProverX64V3Clmul.Ntt.GatheredRun.SrcOutWalks
public import ProverX64V3Clmul.Ntt.GatheredRun.SrcGather
public import ProverAsm.Runtime.X64.CallRule
import all ProverX64V3Clmul.Ntt.GatheredRun.SrcOutWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.StreamWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.CopyWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for a source in the window: the rows of its copies with `memcpy`

`plain_rows` runs a copy from the head of its first row to the end of the block. The group has `R` rows of `n`
words, one after the other at `s`. Row `i` goes to the window at `x`, `8 i I` bytes on, with one call of `memcpy`.

- `SpreadEnv`: where the copy works. The frame starts at `b`, `memcpy` has `S` bytes below it, and both are in the
  claim's stack `Stk`, which no row is in.
- `Spread`: the first rows are in the window. Besides them only the callee's stack and seven slots of the frame change
  (`CopyMem`).
- `plain_row`: one row, with its call.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet

set_option Elab.async false

@[expose] public section

/-- Where row `i` of a group goes: `I` words apart. -/
def outRow (x : BitVec 64) (I i : Nat) : BitVec 64 := x + BitVec.ofNat 64 (8 * (i * I))

/-- **The first `c` rows of `W` bytes are in the window**, from the memory `d0` to `d`, up to the bytes `V`. -/
structure Spread (d0 d : DataMem) (x s : BitVec 64) (W I c : Nat) (V : BitVec 64 → Prop) : Prop where
  done : ∀ i < c, ∀ j < W, d.get? (outRow x I i + BitVec.ofNat 64 j) = d0.get? (s + BitVec.ofNat 64 (i * W + j))
  same : SameOutside d0 d fun q => (∃ i < c, InRange (outRow x I i) W q) ∨ V q
  kept : Kept d0 d

/-- **Where the copy works**, from the memory `d0`: `R` rows of `n` words. -/
structure SpreadEnv [Kraken.Labels] (d0 : DataMem) (x s b : BitVec 64) (R n I S : Nat) (Stk Rd Wr : BitVec 64 → Prop) :
    Prop where
  pos : 0 < n
  snw : s.toNat + R * (8 * n) ≤ 2 ^ 64
  smap : Mapped d0 s (R * (8 * n))
  sacc : ∀ q, InRange s (R * (8 * n)) q → Rd q ∧ ¬ Stk q
  dnw : ∀ i < R, NoWrap (outRow x I i) (8 * n)
  dmap : ∀ i < R, Mapped d0 (outRow x I i) (8 * n)
  dacc : ∀ i < R, ∀ q, InRange (outRow x I i) (8 * n) q →
    Wr q ∧ ¬ Stk q ∧ ¬ InRange s (R * (8 * n)) q ∧ ¬ InRange (gotAddr "memcpy") 8 q
  sep : ∀ i < R, ∀ i' < R, i' ≠ i → ∀ q, InRange (outRow x I i') (8 * n) q → ¬ InRange (outRow x I i) (8 * n) q
  low : S ≤ b.toNat
  high : b.toNat + 520 ≤ 2 ^ 64
  al : b.toNat % 16 = 8
  stk : ∀ q, InRange (b - BitVec.ofNat 64 S) (S + 520) q → Stk q
  fmap : Mapped d0 (b - BitVec.ofNat 64 S) (S + 520)
  facc : ∀ q, Stk q → Rd q ∧ Wr q
  got : WordAt d0 (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat
  gnw : NoWrap (gotAddr "memcpy") 8
  goff : ∀ q, InRange (gotAddr "memcpy") 8 q → Rd q ∧ ¬ Stk q

/-- The frame's words that the rows read, by offset. -/
def plainWords (c : PlainOut) (n I : Nat) (v12 : BitVec 64) : List (Nat × BitVec 64) :=
  [(96, BitVec.ofNat 64 n), (120, BitVec.ofNat 64 (8 * n)), (136, BitVec.ofNat 64 (8 * I)), (128, BitVec.ofNat 64 n)] ++
    c.saved.map fun e => (e.2, v12)

/-- **At row `i` of `R`.** -/
structure PRow (c : PlainOut) (d0 : DataMem) (x s b v12 : BitVec 64) (R n I S i : Nat) (m : MachineData) : Prop where
  rsp : reg m .rsp = b + 8#64
  dR : reg m c.dR = outRow x I i
  r13 : reg m .r13 = s + BitVec.ofNat 64 (i * (8 * n))
  rdi : reg m .rdi = BitVec.ofNat 64 (n * (R - i))
  rP : reg m c.rP = BitVec.ofNat 64 n
  r15 : reg m .r15 = BitVec.ofNat 64 (8 * n)
  df : m.df = false
  words : ∀ w ∈ plainWords c n I v12, WordAt m.dmem (b + BitVec.ofNat 64 w.1) 8 w.2.toNat
  mem : Spread d0 m.dmem x s (8 * n) I i (CopyMem b S)

/-- **After a copy with `memcpy`**, at the end of the block. -/
structure PlainEnd [Host] (c : PlainOut) (k : Nat) (d0 : DataMem) (x s b v12 : BitVec 64) (R n I S : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + c.done)
  rsp : reg st.data .rsp = b + 8#64
  saved : ∀ e ∈ c.saved, reg st.data e.1 = v12
  df : st.data.df = false
  mem : Spread d0 st.data.dmem x s (8 * n) I R (CopyMem b S)

end

public section

variable {d0 : DataMem} {x s b v12 : BitVec 64} {R n I S : Nat} {Stk Rd Wr : BitVec 64 → Prop}

/-! ## The bytes of a copy -/

section
variable [Kraken.Labels]

/-- What a copy writes besides the rows is on the stack. -/
theorem SpreadEnv.mem_stk (E : SpreadEnv d0 x s b R n I S Stk Rd Wr) {q : BitVec 64} (h : CopyMem b S q) : Stk q := by
  rcases h with h | ⟨o, ho, h⟩
  · exact E.stk q (call_in h)
  · have ho' : o + 8 ≤ 520 := (by decide : ∀ o ∈ [24, 40, 48, 96, 120, 128, 136], o + 8 ≤ 520) o ho
    have h8 : (q - (b + BitVec.ofNat 64 o)).toNat < 8 := h
    rw [← BarFix.at_off (b + BitVec.ofNat 64 o) q, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact E.stk _ (stk_frame b S (by omega))

omit [Kraken.Labels] in
/-- A row of the group is in the group. -/
theorem row_group {i j : Nat} (hi : i < R) (hj : j < 8 * n) :
    InRange s (R * (8 * n)) (s + BitVec.ofNat 64 (i * (8 * n) + j)) := by
  have e1 : (i + 1) * (8 * n) = i * (8 * n) + 8 * n := Nat.succ_mul i (8 * n)
  have e2 : (i + 1) * (8 * n) ≤ R * (8 * n) := Nat.mul_le_mul_right _ hi
  exact ProverAsm.Runtime.inRange_ofLt (by omega)

/-- **One row more.** -/
theorem Spread.next (E : SpreadEnv d0 x s b R n I S Stk Rd Wr) {d d' : DataMem} {c : Nat} (hc : c < R)
    (h : Spread d0 d x s (8 * n) I c (CopyMem b S))
    (hb : ∀ j < 8 * n, d'.get? (outRow x I c + BitVec.ofNat 64 j) = d.get? (s + BitVec.ofNat 64 (c * (8 * n) + j)))
    (hs : SameOutside d d' fun q => InRange (outRow x I c) (8 * n) q ∨ CopyMem b S q) (hk : Kept d d') :
    Spread d0 d' x s (8 * n) I (c + 1) (CopyMem b S) := by
  refine ⟨fun i hi j hj => ?_, fun q hq => ?_, fun q hq => hk q (h.kept q hq)⟩
  · by_cases e : i = c
    · subst e
      refine (hb j hj).trans (h.same _ fun h' => ?_)
      have hg : InRange s (R * (8 * n)) (s + BitVec.ofNat 64 (i * (8 * n) + j)) := row_group hc hj
      rcases h' with ⟨i', hi', h'⟩ | h'
      · exact (E.dacc i' (by omega) _ h').2.2.1 hg
      · exact (E.sacc _ hg).2 (E.mem_stk h')
    · have hin : InRange (outRow x I i) (8 * n) (outRow x I i + BitVec.ofNat 64 j) :=
        ProverAsm.Runtime.inRange_ofLt hj
      refine (hs _ fun h' => ?_).trans (h.done i (by omega) j hj)
      rcases h' with h' | h'
      · exact E.sep c hc i (by omega) e _ hin h'
      · exact (E.dacc i (by omega) _ hin).2.1 (E.mem_stk h')
  · refine (hs q fun h' => hq ?_).trans (h.same q fun h' => hq ?_)
    · exact h'.elim (fun h' => .inl ⟨c, Nat.lt_succ_self c, h'⟩) .inr
    · exact h'.elim (fun ⟨i, hi, h'⟩ => .inl ⟨i, Nat.lt_succ_of_lt hi, h'⟩) .inr

/-- A byte of the group or of the GOT slot is as at the start. -/
theorem Spread.off (E : SpreadEnv d0 x s b R n I S Stk Rd Wr) {d : DataMem} {c : Nat} (hc : c ≤ R)
    (h : Spread d0 d x s (8 * n) I c (CopyMem b S)) {q : BitVec 64} (hq : InRange (gotAddr "memcpy") 8 q) :
    d.get? q = d0.get? q :=
  h.same q fun h' => by
    rcases h' with ⟨i, hi, h'⟩ | h'
    · exact (E.dacc i (by omega) q h').2.2.2 hq
    · exact (E.goff q hq).2 (E.mem_stk h')

/-- The bytes of a row are below `2 ^ 64`. -/
theorem SpreadEnv.row_lt (E : SpreadEnv d0 x s b R n I S Stk Rd Wr) (hR : 0 < R) : 8 * n < 2 ^ 64 := by
  have hsn := E.snw
  have e2 : 1 * (8 * n) ≤ R * (8 * n) := Nat.mul_le_mul_right _ hR
  rcases Nat.eq_or_lt_of_le (show 8 * n ≤ 2 ^ 64 by omega) with e | e
  · -- a group from address 0 has the frame in it
    exfalso
    refine (E.sacc b ?_).2 ?_
    · have hs0 : s.toNat = 0 := by omega
      have hb := b.isLt
      rw [NativeRustcX64.Sym.inRange_iff hsn]
      omega
    · have h := E.stk _ (stk_frame b S (o := 0) (by decide))
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  · exact e

end

/-! ## The runs -/

section
variable [Host] {k : Nat} {c : PlainOut} {rt : Runtime} {st : MachineState}

/-- **At the return of `memcpy`** for the row `i`: the row is in the window, and the frame has the row's words. -/
structure PRet (c : PlainOut) (k : Nat) (d0 : DataMem) (x s b v12 : BitVec 64) (R n I S i : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + c.ret)
  rsp : reg st.data .rsp = b + 8#64
  rL : reg st.data c.rL = 0#64
  rP : reg st.data c.rP = BitVec.ofNat 64 n
  r15 : reg st.data .r15 = BitVec.ofNat 64 (8 * n)
  df : st.data.df = false
  words : ∀ w ∈ (24, BitVec.ofNat 64 (n * (R - i))) :: (48, s + BitVec.ofNat 64 (i * (8 * n))) :: (40, outRow x I i) ::
    plainWords c n I v12, WordAt st.data.dmem (b + BitVec.ofNat 64 w.1) 8 w.2.toNat
  mem : Spread d0 st.data.dmem x s (8 * n) I (i + 1) (CopyMem b S)

/-- **A row to the return of its call of `memcpy`.** -/
theorem plain_call (hS : rt.budget ≤ S) (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (C : PlainOutCode c) (E : SpreadEnv d0 x s b R n I S Stk Rd Wr) {i : Nat} (hi : i < R)
    (hpc : st.pc = Host.addrOf (k + c.head)) (A : PRow c d0 x s b v12 R n I S i st.data) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (PRet c k d0 x s b v12 R n I S i) st := by
  obtain ⟨S1, hw, hs, hr⟩ := C.row
  obtain ⟨gs, gw, gm⟩ := slots_get hs
  simp only [rowRegsP, regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hr
  have h1 := E.low
  have h2 := E.high
  have hsn := E.snw
  have hn0 := E.pos
  have hn64 := E.row_lt (by omega)
  have q1 : (i + 1) * (8 * n) = i * (8 * n) + 8 * n := Nat.succ_mul i (8 * n)
  have q2 : (i + 1) * (8 * n) ≤ R * (8 * n) := Nat.mul_le_mul_right _ hi
  have hfm : Mapped st.data.dmem b 520 := fun j hj => A.mem.kept _ (by
    rw [frame_shift b S j]
    exact E.fmap _ (by omega))
  have hgw : WordAt st.data.dmem (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat :=
    E.got.of_agree fun j hj => A.mem.off E (Nat.le_of_lt hi) (ProverAsm.Runtime.inRange_ofLt hj)
  have hwf : (envLC b st.data (Host.addrOf (k + c.ret)).toBitVec).WFRo := by
    refine Env.wf_of_ro ⟨⟨hfm, h2⟩, ⟨hgw.1, E.gnw⟩, trivial⟩ fun r r' a a' m m' hr hne e1 e2 => ?_
    have h3 : r < 2 := (List.getElem?_eq_some_iff.mp e1).1
    have h3' : r' < 2 := (List.getElem?_eq_some_iff.mp e2).1
    rcases (show r = 1 ∨ (r = 0 ∧ r' = 1) by omega) with rfl | ⟨rfl, rfl⟩
    · exact absurd List.mem_cons_self hr
    · cases e1
      cases e2
      refine ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin => ?_
      refine (E.goff _ (ProverAsm.Runtime.inRange_ofLt hj)).2 (E.stk _ ?_)
      have hlt : (gotAddr "memcpy" + BitVec.ofNat 64 j - b).toNat < 520 := hin
      rw [← BarFix.at_off b (gotAddr "memcpy" + BitVec.ofNat 64 j)]
      exact stk_frame b S hlt
  have hm0 : Match (envLC b st.data (Host.addrOf (k + c.ret)).toBitVec) sLineC st.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨A.rsp, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  have hgot : (envLC b st.data (Host.addrOf (k + c.ret)).toBitVec).load 1 0 8 = (Kraken.label! "memcpy").toBitVec := by
    have e : (envLC b st.data (Host.addrOf (k + c.ret)).toBitVec).load 1 0 8 =
        BitVec.ofNat 64 (Kraken.label! "memcpy").toBitVec.toNat := ProverX64V3Clmul.Trace.eval_load (by
      show WordAt st.data.dmem (gotAddr "memcpy" + BitVec.ofNat 64 0) 8 _
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hgw)
    rw [e]
    exact ProverX64V3Clmul.Trace.ofNat_toNat' _
  have stkF : ∀ j < 520, Rd (b + BitVec.ofNat 64 j) ∧ Wr (b + BitVec.ofNat 64 j) := fun j hj =>
    E.facc _ (E.stk _ (stk_frame b S hj))
  -- to the call
  refine (toRun (walk_thenAcc (Rd := Rd) (Wr := Wr) (R := fun s1 =>
    Match (envLC b st.data (Host.addrOf (k + c.ret)).toBitVec) S1 s1.data ∧ s1.pc = Kraken.label! "memcpy" ∧
      retOf s1.data = Host.addrOf (k + c.ret)) hk hw hwf ⟨rfl, trivial⟩ (fun r a m hb j hj => ?_)
    (fun r a m hb hr j hj => ?_) hpc hm0 ⟨?_, trivial⟩)).bindR ?_
  · rcases r with _ | _ | r
    · cases hb
      exact (stkF j hj).1
    · cases hb
      exact (E.goff _ (ProverAsm.Runtime.inRange_ofLt hj)).1
    · simp [envLC, Env.ofMachine] at hb
  · rcases r with _ | _ | r
    · cases hb
      exact (stkF j hj).2
    · exact absurd List.mem_cons_self hr
    · simp [envLC, Env.ofMachine] at hb
  · rintro s1 ⟨hm, -, hp⟩
    refine .done _ ⟨hm, ?_, hp.2⟩
    have e : s1.pc = Int64.ofBitVec ((envLC b st.data (Host.addrOf (k + c.ret)).toBitVec).load 1 0 8) := hp.1
    rw [e, hgot]
    exact Int64.ofBitVec_toBitVec _
  rintro s1 ⟨hm, hpc1, hret⟩
  have hb0 : (envLC b st.data (Host.addrOf (k + c.ret)).toBitVec).regions[0]? = some (b, 520) := rfl
  have hsp : rspOf s1.data = b := (hm.regs .rsp _ g1).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _)
  have hdi : reg s1.data .rdi = outRow x I i := (hm.regs .rdi _ g2).trans A.dR
  have hsi : reg s1.data .rsi = s + BitVec.ofNat 64 (i * (8 * n)) := (hm.regs .rsi _ g3).trans A.r13
  have hdx : (reg s1.data .rdx).toNat = 8 * n := by
    rw [show reg s1.data .rdx = _ from (hm.regs .rdx _ g4).trans A.r15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have h12 : reg s1.data c.rL = 0#64 := by
    refine (hm.regs _ _ g5).trans ?_
    show BinOp.apply .sub .W64 ((envLC b st.data (Host.addrOf (k + c.ret)).toBitVec).load 0 96 8)
      (reg st.data c.rP) = _
    have e : (envLC b st.data (Host.addrOf (k + c.ret)).toBitVec).load 0 96 8 =
        BitVec.ofNat 64 (BitVec.ofNat 64 n).toNat :=
      ProverX64V3Clmul.Trace.eval_load (A.words (96, BitVec.ofNat 64 n) (by simp [plainWords]))
    rw [e, ProverX64V3Clmul.Trace.ofNat_toNat', A.rP]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.sub_self _
  have h14 : reg s1.data c.rP = BitVec.ofNat 64 n := (hm.regs _ _ g6).trans A.rP
  have h15 : reg s1.data .r15 = BitVec.ofNat 64 (8 * n) := (hm.regs .r15 _ g7).trans A.r15
  have hk1 : Kept st.data.dmem s1.data.dmem := hm.kept_ro hwf
  -- the walk writes the return address and three slots
  have e1 : SameOutside st.data.dmem s1.data.dmem (CopyMem b S) := fun p hp => by
    by_cases hin : InRange b 520 p
    · rw [← BarFix.at_off b p] at hp ⊢
      have hlt : (p - b).toNat < 520 := hin
      refine keep_byte hm hb0 gm hin ?_
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false]
      rintro ab (rfl | rfl | rfl | rfl) h'
      · refine hp (.inl ?_)
        have h8 : (p - b).toNat < 8 := h'.2
        rw [frame_shift b S]
        exact ProverAsm.Runtime.inRange_ofLt (by omega)
      · exact hp (.inr ⟨24, by decide, (frame_iff h2 hlt (by decide) (by decide)).mpr h'⟩)
      · exact hp (.inr ⟨48, by decide, (frame_iff h2 hlt (by decide) (by decide)).mpr h'⟩)
      · exact hp (.inr ⟨40, by decide, (frame_iff h2 hlt (by decide) (by decide)).mpr h'⟩)
    · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf gw fun r hr a m hb hin' => ?_
      obtain rfl := List.mem_singleton.mp hr
      rw [hb0] at hb
      cases hb
      exact hin hin'
  -- the row's words in the frame
  have w1 : ∀ w ∈ (24, BitVec.ofNat 64 (n * (R - i))) :: (48, s + BitVec.ofNat 64 (i * (8 * n))) ::
      (40, outRow x I i) :: plainWords c n I v12, WordAt s1.data.dmem (b + BitVec.ofNat 64 w.1) 8 w.2.toNat ∧
        8 ≤ w.1 ∧ w.1 + 8 ≤ 520 := fun w hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨wrote_word hm hb0 (Nat.le_of_ble_eq_true rfl) (gs (24, .reg .rdi) (by simp)) A.rdi,
        Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨wrote_word hm hb0 (Nat.le_of_ble_eq_true rfl) (gs (48, .reg .r13) (by simp)) A.r13,
        Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨wrote_word hm hb0 (Nat.le_of_ble_eq_true rfl) (gs (40, .reg c.dR) (by simp)) A.dR,
        Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
    have ho : (96 ≤ w.1 ∧ w.1 + 8 ≤ 520) := by
      unfold plainWords at hw
      rcases List.mem_append.mp hw with hw | hw
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> simp only <;> decide
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
        obtain ⟨h1, h2⟩ := C.slots e he
        exact ⟨show 96 ≤ e.2 by omega, h2⟩
    refine ⟨(A.words w hw).of_agree fun j hj => ?_, by omega, ho.2⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine keep_byte hm hb0 gm (by omega) ?_
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro ab (rfl | rfl | rfl | rfl) <;> simp only <;> omega
  -- the callee's stack
  have stkS : ∀ p, scratchRet s1.data S p → InRange (b - BitVec.ofNat 64 S) (S + 8) p := fun p hp => by
    unfold scratchRet at hp
    rwa [hsp] at hp
  have hsok : StackOk s1.data S := by
    refine ⟨by rw [hsp]; exact h1, by rw [hsp]; omega, fun j hj => hk1 _ (A.mem.kept _ ?_)⟩
    rw [hsp]
    exact E.fmap j (by omega)
  -- the row's bytes, in the window and in the group
  have din : ∀ j < 8 * n, InRange (outRow x I i) (8 * n) (outRow x I i + BitVec.ofNat 64 j) := fun j hj =>
    ProverAsm.Runtime.inRange_ofLt hj
  have sin : ∀ j < 8 * n, InRange s (R * (8 * n)) (s + BitVec.ofNat 64 (i * (8 * n)) + BitVec.ofNat 64 j) :=
    fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact row_group hi hj
  have smp : ∀ j < 8 * n, (s1.data.dmem.get? (s + BitVec.ofNat 64 (i * (8 * n)) + BitVec.ofNat 64 j)).isSome :=
    fun j hj => hk1 _ (A.mem.kept _ (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact E.smap _ (by omega)))
  have loff : ∀ j < 8 * n, ¬ InRange (b - BitVec.ofNat 64 S) (S + 8) (outRow x I i + BitVec.ofNat 64 j) :=
    fun j hj h' => (E.dacc i hi _ (din j hj)).2.1 (E.stk _ (call_in h'))
  have hpos : 0 < 8 * n := by omega
  have hpre : MemcpyPre s1.data ∧ StackOk s1.data S ∧ CallRule s1.data ∧
      (∀ p, InRange (reg s1.data .rsi) (reg s1.data .rdx).toNat p ∨ scratchRet s1.data S p → Rd p) ∧
      ∀ p, InRange (reg s1.data .rdi) (reg s1.data .rdx).toNat p ∨ scratchRet s1.data S p → Wr p := by
    refine ⟨⟨ProverX64V3Clmul.Runtime.StackOk.mono hsok (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩, hsok,
      .of (by rw [hsp]; exact E.al) (hm.df.trans A.df), fun p hp => ?_, fun p hp => ?_⟩
    · show Mapped s1.data.dmem (reg s1.data .rdi) (reg s1.data .rdx).toNat
      rw [hdi, hdx]
      exact fun j hj => hk1 _ (A.mem.kept _ (E.dmap i hi j hj))
    · show Mapped s1.data.dmem (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [hsi, hdx]
      exact smp
    · show NoWrap (reg s1.data .rdi) (reg s1.data .rdx).toNat
      rw [hdi, hdx]
      exact E.dnw i hi
    · show NoWrap (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [hsi, hdx]
      unfold NoWrap
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    · show Apart (reg s1.data .rdi) (reg s1.data .rdx).toNat (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [hdi, hsi, hdx]
      exact ProverX64V3Clmul.Trace.apart_of_not_inRange hpos hpos fun j hj h' =>
        (E.dacc i hi _ h').2.2.1 (sin j hj)
    · show Apart (reg s1.data .rdi) (reg s1.data .rdx).toNat (rspOf s1.data) 8
      rw [hdi, hdx, hsp]
      exact ProverX64V3Clmul.Trace.apart_of_not_inRange hpos (by decide) fun j hj h' =>
        (E.dacc i hi _ h').2.1 (E.stk _ (stk_frame b S (by omega)))
    · rcases hp with hp | hp
      · rw [hsi, hdx] at hp
        exact (E.sacc p (inRange_part (by omega) hp)).1
      · exact (E.facc p (E.stk p (call_in (stkS p hp)))).1
    · rcases hp with hp | hp
      · rw [hdi, hdx] at hp
        exact (E.dacc i hi p hp).1
      · exact (E.facc p (E.stk p (call_in (stkS p hp)))).2
  have hcall := X64.memcpyR_claim (Rd := Rd) (Wr := Wr) hS s1.data hpre
  have es : (⟨s1.data, Kraken.label! "memcpy"⟩ : MachineState) = s1 := by
    show _ = (⟨s1.data, s1.pc⟩ : MachineState)
    rw [hpc1]
  rw [es] at hcall
  refine Eventually.monoR hcall fun s2 h => ?_
  obtain ⟨hpc2, hsp2, hU, hdf2⟩ := h
  obtain ⟨hcp, hso, hk2, hsv⟩ := ProverAsm.Witness.X64.Tramp.Copied.of_memcpy hU (by rw [hsi, hdx]; exact smp) (by
    rw [hdi, hdx]
    exact fun j hj h' => loff j hj (stkS _ (BarFix.toRet h')))
  rw [hdi, hsi, hdx] at hcp
  rw [hdi, hdx] at hso
  have e2 : SameOutside s1.data.dmem s2.data.dmem fun p =>
      InRange (outRow x I i) (8 * n) p ∨ InRange (b - BitVec.ofNat 64 S) (S + 8) p := fun p hp =>
    hso p fun h' => hp (h'.imp_right fun h' => stkS p (BarFix.toRet h'))
  refine ⟨hpc2.trans hret, hsp2.trans (by rw [hsp]), (hsv _ C.keeps.2.2.2).trans h12, (hsv _ C.keeps.2.2.1).trans h14,
    (hsv .r15 rfl).trans h15, hdf2, fun w hw => ?_, A.mem.next E hi (fun j hj => ?_) (fun p hp => ?_) fun p hp =>
      hk2 p (hk1 p hp)⟩
  · obtain ⟨hw1, h8, h520⟩ := w1 w hw
    refine hw1.of_agree fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine e2 _ fun h' => ?_
    rcases h' with h' | h'
    · exact (E.dacc i hi _ h').2.1 (E.stk _ (stk_frame b S (by omega)))
    · have e := NativeRustcX64.Sym.toNat_add_ofNat b (w.1 + j) (by omega)
      have e' := ProverAsm.Commit.X64.toNat_sub_ofNat h1
      rw [NativeRustcX64.Sym.inRange_iff (by omega), e, e'] at h'
      omega
  · rw [hcp j hj, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact e1 _ fun h' => (E.sacc _ (sin j hj)).2 (E.mem_stk h')
  · exact (e2 p fun h' => hp (h'.imp_right .inl)).trans (e1 p fun h' => hp (.inr h'))

/-- **A row**, then the next one or the end of the block. -/
theorem plain_row (hS : rt.budget ≤ S) (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (C : PlainOutCode c) (E : SpreadEnv d0 x s b R n I S Stk Rd Wr) {i : Nat} (hi : i < R)
    (hpc : st.pc = Host.addrOf (k + c.head)) (A : PRow c d0 x s b v12 R n I S i st.data) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (fun s' =>
      (i + 1 < R → s'.pc = Host.addrOf (k + c.head) ∧ PRow c d0 x s b v12 R n I S (i + 1) s'.data) ∧
      (i + 1 = R → PlainEnd c k d0 x s b v12 R n I S s')) st := by
  refine (plain_call hS hk C E hi hpc A).bindR fun s1 B => ?_
  obtain ⟨S0, S1, hw, gz, hr, hsv⟩ := C.back
  simp only [endRegsP, regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨g1, g2, g3, g4, g6, g7⟩ := hr
  have hsn := E.snw
  have hn0 := E.pos
  have hn64 := E.row_lt (by omega)
  have hfm : Mapped s1.data.dmem b 520 := fun j hj => B.mem.kept _ (by
    rw [frame_shift b S j]
    exact E.fmap _ (by omega))
  have hwf : (envR b s1.data).WFRo := envR_wf hfm E.high
  have hm0 : Match (envR b s1.data) sRowB s1.data :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨B.rsp, trivial⟩ trivial trivial trivial
  have word : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ (24, BitVec.ofNat 64 (n * (R - i))) ::
      (48, s + BitVec.ofNat 64 (i * (8 * n))) :: (40, outRow x I i) :: plainWords c n I v12 →
      (envR b s1.data).load 0 o 8 = v := fun h =>
    (envR_load (B.words _ h)).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  have hleft : rowLeftP.eval (envR b s1.data) = BitVec.ofNat 64 (n * (R - (i + 1))) := by
    show BinOp.apply .sub .W64 ((envR b s1.data).load 0 24 8) ((envR b s1.data).load 0 128 8) = _
    rw [word (o := 24) (v := BitVec.ofNat 64 (n * (R - i))) (by simp),
      word (o := 128) (v := BitVec.ofNat 64 n) (by simp [plainWords])]
    exact sub_step hi
  have hle : n * (R - (i + 1)) < 2 ^ 64 := by
    have h1 : n * (R - (i + 1)) ≤ n * R := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h2 : n * 1 ≤ n * R := Nat.mul_le_mul_left _ (by omega)
    have e : R * (8 * n) = 8 * (n * R) := by rw [Nat.mul_left_comm, Nat.mul_comm R n]
    omega
  -- the row has one piece
  have hone : (cAtMostO (.reg c.rP) (.reg c.rL)).eval (envR b s1.data) = false := by
    have e : (cAtMostO (.reg c.rP) (.reg c.rL)).eval (envR b s1.data) = ((low .W64 (reg s1.data c.rP)).ult
      (low .W64 (reg s1.data c.rL)) || low .W64 (reg s1.data c.rP) == low .W64 (reg s1.data c.rL)) := rfl
    refine Bool.eq_false_iff.mpr fun h => ?_
    rw [e] at h
    exact Nat.lt_irrefl 0 ((le_test (m := n) (n := 0) hn0 (by omega) (by omega) B.rP B.rL).mp h)
  have hcond : (cAtMostO (.load 0 128 8) rowLeftP).eval (envR b s1.data) = true ↔ i + 1 < R := by
    have e : (cAtMostO (.load 0 128 8) rowLeftP).eval (envR b s1.data) =
      ((low .W64 ((envR b s1.data).load 0 128 8)).ult (low .W64 (rowLeftP.eval (envR b s1.data))) ||
        low .W64 ((envR b s1.data).load 0 128 8) == low .W64 (rowLeftP.eval (envR b s1.data))) := rfl
    rw [e, le_test (m := n) (n := R - (i + 1)) hn0 (by omega) hle
      (word (o := 128) (v := BitVec.ofNat 64 n) (by simp [plainWords])) hleft]
    omega
  have hd : ∀ s2 : MachineState, Match (envR b s1.data) S1 s2.data →
      ∀ q, s2.data.dmem.get? q = s1.data.dmem.get? q := fun s2 hm q =>
    ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf gz fun r hr => absurd hr List.not_mem_nil
  have hmem : ∀ s2 : MachineState, Match (envR b s1.data) S1 s2.data →
      Spread d0 s2.data.dmem x s (8 * n) I (i + 1) (CopyMem b S) := fun s2 hm =>
    ⟨fun i' hi' j hj => (hd s2 hm _).trans (B.mem.done i' hi' j hj),
      fun q hq => (hd s2 hm q).trans (B.mem.same q hq), fun q hq => by
        rw [hd s2 hm]
        exact B.mem.kept q hq⟩
  refine toRun (walk_thenAcc hk hw hwf ⟨trivial, trivial, trivial, trivial⟩ (fun r a m hb j hj => ?_)
    (fun r a m hb hr j hj => ?_) B.pc hm0 ⟨?_, ?_, ?_, trivial⟩)
  · rcases r with _ | r
    · cases hb
      exact (E.facc _ (E.stk _ (stk_frame b S hj))).1
    · simp [envR, Env.ofMachine] at hb
  · rcases r with _ | r
    · exact absurd List.mem_cons_self hr
    · simp [envR, Env.ofMachine] at hb
  · rintro s2 ⟨-, hcs, -⟩
    exact absurd (hone.symm.trans hcs.1) Bool.false_ne_true
  · rintro s2 ⟨hm, hcs, hpc2⟩
    have hm : Match (envR b s1.data) S1 s2.data := hm
    have hlt := hcond.mp hcs.1
    refine .done _ ⟨fun _ => ⟨hpc2, hm.regs .rsp _ g1, (hm.regs _ _ g3).trans ?_, (hm.regs .r13 _ g4).trans ?_,
      (hm.regs .rdi _ g2).trans hleft, (hm.regs _ _ g6).trans B.rP, (hm.regs .r15 _ g7).trans B.r15,
      hm.df.trans B.df, fun w hw => ?_, hmem s2 hm⟩, fun h => absurd hlt (by omega)⟩
    · show BinOp.apply .add .W64 ((envR b s1.data).load 0 136 8) ((envR b s1.data).load 0 40 8) = _
      rw [ProverX64V3Clmul.Trace.add_apply, word (o := 136) (v := BitVec.ofNat 64 (8 * I)) (by simp [plainWords]),
        word (o := 40) (v := outRow x I i) (by simp)]
      unfold outRow
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 8 * (i * I) + 8 * I = 8 * ((i + 1) * I) by rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]]
    · show BinOp.apply .add .W64 ((envR b s1.data).load 0 120 8) ((envR b s1.data).load 0 48 8) = _
      rw [ProverX64V3Clmul.Trace.add_apply, word (o := 120) (v := BitVec.ofNat 64 (8 * n)) (by simp [plainWords]),
        word (o := 48) (v := s + BitVec.ofNat 64 (i * (8 * n))) (by simp), BitVec.add_comm, BitVec.add_assoc,
        ← BitVec.ofNat_add, show i * (8 * n) + 8 * n = (i + 1) * (8 * n) from (Nat.succ_mul i (8 * n)).symm]
    · exact (B.words w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))).of_agree
        fun j _ => hd s2 hm _
  · rintro s2 ⟨hm, hcs, hpc2⟩
    have hm : Match (envR b s1.data) S1 s2.data := hm
    have hcs' : (cAtMostO (.load 0 128 8) rowLeftP).eval (envR b s1.data) = false := hcs.1
    refine .done _ ⟨fun h => absurd (hcs'.symm.trans (hcond.mpr h)) Bool.false_ne_true, fun h => ?_⟩
    have hM := hmem s2 hm
    rw [h] at hM
    refine ⟨hpc2, hm.regs .rsp _ g1, fun e he => ?_,
      hm.df.trans B.df, hM⟩
    have h1 := List.all_eq_true.mp hsv (e.1, .load 0 e.2 8) (List.mem_map.mpr ⟨e, he, rfl⟩)
    exact (hm.regs e.1 _ (of_decide_eq_true h1)).trans (word (o := e.2) (v := v12) (by
      unfold plainWords
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.mpr ⟨e, he, rfl⟩))))))

/-- **All the rows**, from the row `i`. -/
theorem plain_rows (hS : rt.budget ≤ S) (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (C : PlainOutCode c) (E : SpreadEnv d0 x s b R n I S Stk Rd Wr) :
    ∀ (r i : Nat) (st : MachineState), i + (r + 1) = R → st.pc = Host.addrOf (k + c.head) →
      PRow c d0 x s b v12 R n I S i st.data →
      Eventually (RunStepIn Host.exe rt.loose Rd Wr) (PlainEnd c k d0 x s b v12 R n I S) st
  | 0, i, st, hr, hpc, A => (plain_row hS hk C E (by omega) hpc A).monoR fun _ h => h.2 (by omega)
  | r + 1, i, st, hr, hpc, A => (plain_row hS hk C E (by omega) hpc A).bindR fun s' h =>
      plain_rows hS hk C E r (i + 1) s' (by omega) (h.1 (by omega)).1 (h.1 (by omega)).2

end

end

#guard_axioms plain_rows

end ProverX64V3Clmul.Ntt.GatheredRun
