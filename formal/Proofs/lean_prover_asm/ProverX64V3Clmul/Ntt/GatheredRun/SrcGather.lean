module

public import ProverX64V3Clmul.Ntt.GatheredRun.SrcWalks
public import ProverX64V3Clmul.Ntt.GatheredRun.CopyRun
public import ProverAsm.Runtime.X64.CallRule
import all ProverX64V3Clmul.Ntt.GatheredRun.SrcWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.StreamWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.CopyWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for a source in place: the rows gathered into the stage

A task copies its rows of the window's first block to the stage, one call of `memcpy` a row. The rows are `I` bytes
apart in the window, and have `n` words. `gather_rows` runs the loop, from its head (497) to its end (511).

- `GatherEnv`: where the loop works. The frame starts at `b`, `memcpy` has `S` bytes below it, and both are in the
  claim's stack `Stk`, which no row and no byte of the stage is in.
- `Filled`: the first rows are in the stage. Besides them only the callee's stack and the return address change.
- `gather_turn`: one row, with its call.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet

set_option Elab.async false

@[expose] public section

/-- **The first `c` rows of `W` bytes are gathered** at `s`, from the memory `d0` to `d`. Row `i` is at `x`, `i * I`
bytes on. -/
structure Filled (d0 d : DataMem) (x s b : BitVec 64) (W I S c : Nat) : Prop where
  done : ∀ i < c, ∀ j < W, d.get? (s + BitVec.ofNat 64 (i * W + j)) =
    d0.get? (x + BitVec.ofNat 64 (i * I) + BitVec.ofNat 64 j)
  same : SameOutside d0 d fun q => InRange s (c * W) q ∨ InRange (b - BitVec.ofNat 64 S) (S + 8) q
  kept : Kept d0 d

/-- **Where the loop works**, from the memory `d0`: `R` rows of `n` words. -/
structure GatherEnv (d0 : DataMem) (x s b : BitVec 64) (R n I S : Nat) (Stk Rd Wr : BitVec 64 → Prop) : Prop where
  pos : 0 < n
  snw : s.toNat + R * (8 * n) ≤ 2 ^ 64
  smap : Mapped d0 s (R * (8 * n))
  sacc : ∀ q, InRange s (R * (8 * n)) q → Wr q ∧ ¬ Stk q
  rnw : ∀ i < R, NoWrap (x + BitVec.ofNat 64 (i * I)) (8 * n)
  rmap : ∀ i < R, Mapped d0 (x + BitVec.ofNat 64 (i * I)) (8 * n)
  racc : ∀ i < R, ∀ q, InRange (x + BitVec.ofNat 64 (i * I)) (8 * n) q →
    Rd q ∧ ¬ Stk q ∧ ¬ InRange s (R * (8 * n)) q
  low : S ≤ b.toNat
  high : b.toNat + 520 ≤ 2 ^ 64
  al : b.toNat % 16 = 8
  stk : ∀ q, InRange (b - BitVec.ofNat 64 S) (S + 520) q → Stk q
  fmap : Mapped d0 (b - BitVec.ofNat 64 S) (S + 520)
  facc : ∀ q, Stk q → Rd q ∧ Wr q

/-- **At row `i`** of the loop, the frame as in the memory `f`. -/
structure GRow [Kraken.Labels] (d0 f : DataMem) (x s b : BitVec 64) (R n I S i : Nat) (m : MachineData) : Prop where
  rsp : reg m .rsp = b + 8#64
  r13 : reg m .r13 = s + BitVec.ofNat 64 (i * (8 * n))
  r15 : reg m .r15 = x + BitVec.ofNat 64 (i * I)
  rbp : reg m .rbp = BitVec.ofNat 64 (n * (R - i))
  r12 : reg m .r12 = (Kraken.label! "memcpy").toBitVec
  df : m.df = false
  frame : ∀ o, 8 ≤ o → o < 520 → m.dmem.get? (b + BitVec.ofNat 64 o) = f.get? (b + BitVec.ofNat 64 o)
  mem : Filled d0 m.dmem x s b (8 * n) I S i

/-- The environment of a turn: the frame. -/
def envGW (b : BitVec 64) (d : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine d [(b, 520)] (ret := ret) with roRegions := [] }

end

public section

variable {d0 f : DataMem} {x s b : BitVec 64} {R n I S : Nat} {Stk Rd Wr : BitVec 64 → Prop}

/-- What a leaf that `slotsOk` accepts writes. -/
theorem slots_get {m : Nat} {rs : List (Nat × Nat)} {ws : List (Nat × Sym)} {S' : SState}
    (h : slotsOk m rs ws S' = true) :
    (∀ w ∈ ws, ProverX64V3Clmul.Runtime.wroteAt 0 w.1 8 w.2 S'.mem = true) ∧
      ProverX64V3Clmul.Trace.writesIn [0] S' = true ∧
      ProverX64V3Clmul.Runtime.keepsOff 0 m (rs ++ ws.map fun w => (w.1, w.1 + 8)) S'.mem = true := by
  unfold slotsOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨List.all_eq_true.mp h.1.1, h.1.2, h.2⟩

/-- A part of the bytes from `a`, from `A` on. -/
theorem inRange_part {a q : BitVec 64} {A W N : Nat} (hN : A + W ≤ N) (h : InRange (a + BitVec.ofNat 64 A) W q) :
    InRange a N q := by
  have hlt : (q - (a + BitVec.ofNat 64 A)).toNat < W := h
  rw [← BarFix.at_off (a + BitVec.ofNat 64 A) q, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ProverAsm.Runtime.inRange_ofLt (by omega)

/-! ## The bytes of the loop -/

/-- **One row more.** -/
theorem Filled.next (E : GatherEnv d0 x s b R n I S Stk Rd Wr) {d d' : DataMem} {c : Nat} (hc : c < R)
    (h : Filled d0 d x s b (8 * n) I S c)
    (hb : ∀ j < 8 * n, d'.get? (s + BitVec.ofNat 64 (c * (8 * n)) + BitVec.ofNat 64 j) =
      d.get? (x + BitVec.ofNat 64 (c * I) + BitVec.ofNat 64 j))
    (hs : SameOutside d d' fun q => InRange (s + BitVec.ofNat 64 (c * (8 * n))) (8 * n) q ∨
      InRange (b - BitVec.ofNat 64 S) (S + 8) q) (hk : Kept d d') :
    Filled d0 d' x s b (8 * n) I S (c + 1) := by
  have e1 : (c + 1) * (8 * n) = c * (8 * n) + 8 * n := Nat.succ_mul c (8 * n)
  have e2 : (c + 1) * (8 * n) ≤ R * (8 * n) := Nat.mul_le_mul_right _ hc
  have hsn := E.snw
  have hn0 := E.pos
  refine ⟨fun i hi j hj => ?_, fun q hq => ?_, fun q hq => hk q (h.kept q hq)⟩
  · by_cases e : i = c
    · subst e
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      refine (hb j hj).trans (h.same _ fun h' => ?_)
      obtain ⟨-, h2, h3⟩ := E.racc i hc _ (ProverAsm.Runtime.inRange_ofLt hj)
      rcases h' with h' | h'
      · exact h3 (Nat.lt_of_lt_of_le h' (Nat.mul_le_mul_right _ (Nat.le_of_lt hc)))
      · exact h2 (E.stk _ (call_in h'))
    · have hlt : i < c := by omega
      have e3 : (i + 1) * (8 * n) = i * (8 * n) + 8 * n := Nat.succ_mul i (8 * n)
      have e4 : (i + 1) * (8 * n) ≤ c * (8 * n) := Nat.mul_le_mul_right _ hlt
      refine (hs _ fun h' => ?_).trans (h.done i hlt j hj)
      rcases h' with h' | h'
      · have t1 := NativeRustcX64.Sym.toNat_add_ofNat s (c * (8 * n)) (by omega)
        have t2 := NativeRustcX64.Sym.toNat_add_ofNat s (i * (8 * n) + j) (by omega)
        rw [NativeRustcX64.Sym.inRange_iff (by omega), t1, t2] at h'
        omega
      · exact (E.sacc _ (ProverAsm.Runtime.inRange_ofLt (by omega))).2 (E.stk _ (call_in h'))
  · refine (hs q fun h' => hq ?_).trans (h.same q fun h' => hq ?_)
    · exact h'.elim (fun h' => .inl (inRange_part (Nat.le_of_eq e1.symm) h')) .inr
    · exact h'.elim (fun h' => .inl (Nat.lt_of_lt_of_le h' (by omega))) .inr

/-! ## The runs -/

section
variable [Host] {k : Nat} {rt : Runtime} {st : MachineState}

omit [Host] in
/-- The environment of a turn is well formed. -/
theorem envGW_wf {d : MachineData} {ret : BitVec 64} (hm : Mapped d.dmem b 520) (hb : b.toNat + 520 ≤ 2 ^ 64) :
    (envGW b d ret).WFRo := by
  refine Env.wf_of_ro ⟨⟨hm, hb⟩, trivial⟩ fun r r' _ _ _ _ _ hne e1 e2 => ?_
  have h3 : r < 1 := (List.getElem?_eq_some_iff.mp e1).1
  have h3' : r' < 1 := (List.getElem?_eq_some_iff.mp e2).1
  exact absurd (by omega) hne

omit [Host] in
/-- The accesses of a walk of the loop. -/
theorem envGW_acc {d : MachineData} {ret : BitVec 64} (E : GatherEnv d0 x s b R n I S Stk Rd Wr) (r : Nat)
    (a : BitVec 64) (m : Nat) (hb : (envGW b d ret).regions[r]? = some (a, m)) (j : Nat) (hj : j < m) :
    Rd (a + BitVec.ofNat 64 j) ∧ Wr (a + BitVec.ofNat 64 j) := by
  rcases r with _ | r
  · cases hb
    exact E.facc _ (E.stk _ (stk_frame b S hj))
  · simp [envGW, Env.ofMachine] at hb

/-- **One row**, with its call of `memcpy`: then the next row, or the end of the loop. -/
theorem gather_turn (hS : rt.budget ≤ S) (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (E : GatherEnv d0 x s b R n I S Stk Rd Wr) (hw : WordAt f (b + BitVec.ofNat 64 24) 8 n)
    (hI : WordAt f (b + BitVec.ofNat 64 40) 8 (BitVec.ofNat 64 I).toNat) {i : Nat} (hi : i < R)
    (hpc : st.pc = Host.addrOf (k + 497)) (A : GRow d0 f x s b R n I S i st.data) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (fun s' => GRow d0 f x s b R n I S (i + 1) s'.data ∧
      (i + 1 < R → s'.pc = Host.addrOf (k + 497)) ∧ (i + 1 = R → s'.pc = Host.addrOf (k + 511))) st := by
  obtain ⟨S1, hw1, hs1, hr1⟩ := wWRow_run
  obtain ⟨S2, hw2, hs2, hr2⟩ := wWRowBack_run
  obtain ⟨-, gw, gm⟩ := slots_get hs1
  have gm : ProverX64V3Clmul.Runtime.keepsOff 0 520 [(0, 8)] S1.mem = true := gm
  obtain ⟨-, gz, -⟩ := slots_get hs2
  simp only [regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hr1 hr2
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hr1
  obtain ⟨r1, r2, r3, r4, r5⟩ := hr2
  have h1 := E.low
  have h2 := E.high
  have hsn := E.snw
  have hn0 := E.pos
  have q1 : (i + 1) * (8 * n) = i * (8 * n) + 8 * n := Nat.succ_mul i (8 * n)
  have q2 : (i + 1) * (8 * n) ≤ R * (8 * n) := Nat.mul_le_mul_right _ hi
  have hn64 : 8 * n < 2 ^ 64 := by
    rcases Nat.eq_or_lt_of_le (show 8 * n ≤ 2 ^ 64 by omega) with e | e
    · -- a stage from address 0 has the frame in it
      exfalso
      refine (E.sacc b ?_).2 ?_
      · have hs0 : s.toNat = 0 := by omega
        have hb := b.isLt
        rw [NativeRustcX64.Sym.inRange_iff hsn]
        omega
      · have h := E.stk _ (stk_frame b S (o := 0) (by decide))
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    · exact e
  -- the frame
  have hfm : Mapped st.data.dmem b 520 := fun j hj => A.mem.kept _ (by
    rw [frame_shift b S j]
    exact E.fmap _ (by omega))
  have hwf : (envGW b st.data (Host.addrOf (k + 506)).toBitVec).WFRo := envGW_wf hfm h2
  have hm0 : Match (envGW b st.data (Host.addrOf (k + 506)).toBitVec) sHeadC st.data :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨A.rsp, trivial⟩ trivial trivial trivial
  -- a word of the frame
  have word : ∀ (d : MachineData) (ret : BitVec 64) (o v : Nat), o + 8 ≤ 520 → 8 ≤ o →
      (∀ o, 8 ≤ o → o < 520 → d.dmem.get? (b + BitVec.ofNat 64 o) = f.get? (b + BitVec.ofNat 64 o)) →
      WordAt f (b + BitVec.ofNat 64 o) 8 v → (envGW b d ret).load 0 o 8 = BitVec.ofNat 64 v :=
    fun d ret o v h8 h0 hf h => ProverX64V3Clmul.Trace.eval_load (by
      show WordAt d.dmem (b + BitVec.ofNat 64 o) 8 v
      refine h.of_agree fun j hj => ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hf (o + j) (by omega) (by omega))
  have v24 := word st.data (Host.addrOf (k + 506)).toBitVec 24 n (by decide) (by decide) A.frame hw
  refine Eventually.bindR (toRun (walk_thenAcc hk hw1 hwf ⟨rfl, trivial⟩
    (fun r a m hb j hj => (envGW_acc E r a m hb j hj).1) (fun r a m hb _ j hj => (envGW_acc E r a m hb j hj).2) hpc hm0
    (R := fun s1 => Match (envGW b st.data (Host.addrOf (k + 506)).toBitVec) S1 s1.data ∧
      s1.pc = Kraken.label! "memcpy" ∧ retOf s1.data = Host.addrOf (k + 506))
    ⟨fun s1 ⟨hm, _, hp⟩ => .done _ ⟨hm, ?_, hp.2⟩, trivial⟩)) ?_
  · have e : s1.pc = Int64.ofBitVec (reg st.data .r12) := hp.1
    rw [e, A.r12]
    exact Int64.ofBitVec_toBitVec _
  rintro s1 ⟨hm, hpc1, hret⟩
  have hsp : rspOf s1.data = b := (hm.regs .rsp _ g1).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _)
  have hdi : reg s1.data .rdi = s + BitVec.ofNat 64 (i * (8 * n)) := (hm.regs .rdi _ g8).trans A.r13
  have hsi : reg s1.data .rsi = x + BitVec.ofNat 64 (i * I) := (hm.regs .rsi _ g9).trans A.r15
  -- a row's bytes, as the code computes them
  have hrow : (Sym.bin .mul .W64 (.load 0 24 8) (.lit 8)).eval (envGW b st.data (Host.addrOf (k + 506)).toBitVec) =
      BitVec.ofNat 64 (8 * n) := by
    show BinOp.apply .mul .W64 ((envGW b st.data (Host.addrOf (k + 506)).toBitVec).load 0 24 8)
      (BitVec.ofNat 64 8) = _
    rw [v24]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  have hbx : reg s1.data .rbx = BitVec.ofNat 64 (8 * n) := (hm.regs .rbx _ g7).trans hrow
  have hdx : (reg s1.data .rdx).toNat = 8 * n := by
    rw [show reg s1.data .rdx = _ from (hm.regs .rdx _ g10).trans hrow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have h14 : reg s1.data .r14 = BitVec.ofNat 64 n := (hm.regs .r14 _ g5).trans v24
  have hbp : reg s1.data .rbp = BitVec.ofNat 64 (n * (R - (i + 1))) := by
    refine (hm.regs .rbp _ g6).trans ?_
    show BinOp.apply .sub .W64 (reg st.data .rbp)
      ((envGW b st.data (Host.addrOf (k + 506)).toBitVec).load 0 24 8) = _
    rw [A.rbp, v24]
    exact sub_step hi
  have hk1 : Kept st.data.dmem s1.data.dmem := hm.kept_ro hwf
  -- the walk writes the return address only
  have e1 : SameOutside st.data.dmem s1.data.dmem (InRange (b - BitVec.ofNat 64 S) (S + 8)) := fun p hp => by
    have hb0 : (envGW b st.data (Host.addrOf (k + 506)).toBitVec).regions[0]? = some (b, 520) := rfl
    by_cases hin : InRange b 520 p
    · rw [← BarFix.at_off b p] at hp ⊢
      refine keep_byte hm hb0 gm hin ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro ab rfl ⟨-, h8⟩
      have h8 : (p - b).toNat < 8 := h8
      refine hp ?_
      rw [frame_shift b S]
      exact ProverAsm.Runtime.inRange_ofLt (by omega)
    · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf gw fun r hr a m hb hin' => ?_
      obtain rfl := List.mem_singleton.mp hr
      rw [hb0] at hb
      cases hb
      exact hin hin'
  -- the callee's stack
  have stkS : ∀ p, scratchRet s1.data S p → InRange (b - BitVec.ofNat 64 S) (S + 8) p := fun p hp => by
    unfold scratchRet at hp
    rwa [hsp] at hp
  have hsok : StackOk s1.data S := by
    refine ⟨by rw [hsp]; exact h1, by rw [hsp]; omega, fun j hj => hk1 _ (A.mem.kept _ ?_)⟩
    rw [hsp]
    exact E.fmap j (by omega)
  -- the row's bytes, in the stage and in the window
  have hin : ∀ q, InRange (s + BitVec.ofNat 64 (i * (8 * n))) (8 * n) q → InRange s (R * (8 * n)) q := fun q hq =>
    inRange_part (by omega) hq
  have rin : ∀ j < 8 * n, InRange (x + BitVec.ofNat 64 (i * I)) (8 * n)
      (x + BitVec.ofNat 64 (i * I) + BitVec.ofNat 64 j) := fun j hj => ProverAsm.Runtime.inRange_ofLt hj
  have smp : ∀ j < 8 * n, (s1.data.dmem.get? (x + BitVec.ofNat 64 (i * I) + BitVec.ofNat 64 j)).isSome :=
    fun j hj => hk1 _ (A.mem.kept _ (E.rmap i hi j hj))
  have loff : ∀ j < 8 * n, ¬ InRange (b - BitVec.ofNat 64 S) (S + 8)
      (s + BitVec.ofNat 64 (i * (8 * n)) + BitVec.ofNat 64 j) := fun j hj h' =>
    (E.sacc _ (hin _ (ProverAsm.Runtime.inRange_ofLt hj))).2 (E.stk _ (call_in h'))
  have hpos : 0 < 8 * n := by omega
  have hpre : MemcpyPre s1.data ∧ StackOk s1.data S ∧ CallRule s1.data ∧
      (∀ p, InRange (reg s1.data .rsi) (reg s1.data .rdx).toNat p ∨ scratchRet s1.data S p → Rd p) ∧
      ∀ p, InRange (reg s1.data .rdi) (reg s1.data .rdx).toNat p ∨ scratchRet s1.data S p → Wr p := by
    refine ⟨⟨ProverX64V3Clmul.Runtime.StackOk.mono hsok (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩, hsok,
      .of (by rw [hsp]; exact E.al) (hm.df.trans A.df), fun p hp => ?_, fun p hp => ?_⟩
    · show Mapped s1.data.dmem (reg s1.data .rdi) (reg s1.data .rdx).toNat
      rw [hdi, hdx]
      exact fun j hj => hk1 _ (A.mem.kept _ (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact E.smap _ (by omega)))
    · show Mapped s1.data.dmem (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [hsi, hdx]
      exact smp
    · show NoWrap (reg s1.data .rdi) (reg s1.data .rdx).toNat
      rw [hdi, hdx]
      unfold NoWrap
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    · show NoWrap (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [hsi, hdx]
      exact E.rnw i hi
    · show Apart (reg s1.data .rdi) (reg s1.data .rdx).toNat (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [hdi, hsi, hdx]
      exact ProverX64V3Clmul.Trace.apart_of_not_inRange hpos hpos fun j hj h' =>
        (E.racc i hi _ (rin j hj)).2.2 (hin _ h')
    · show Apart (reg s1.data .rdi) (reg s1.data .rdx).toNat (rspOf s1.data) 8
      rw [hdi, hdx, hsp]
      exact ProverX64V3Clmul.Trace.apart_of_not_inRange hpos (by decide) fun j hj h' =>
        (E.sacc _ (hin _ h')).2 (E.stk _ (stk_frame b S (by omega)))
    · rcases hp with hp | hp
      · rw [hsi, hdx] at hp
        exact (E.racc i hi p hp).1
      · exact (E.facc p (E.stk p (call_in (stkS p hp)))).1
    · rcases hp with hp | hp
      · rw [hdi, hdx] at hp
        exact (E.sacc p (hin p hp)).1
      · exact (E.facc p (E.stk p (call_in (stkS p hp)))).2
  have hcall := X64.memcpyR_claim (Rd := Rd) (Wr := Wr) hS s1.data hpre
  have es : (⟨s1.data, Kraken.label! "memcpy"⟩ : MachineState) = s1 := by
    show _ = (⟨s1.data, s1.pc⟩ : MachineState)
    rw [hpc1]
  rw [es] at hcall
  refine Eventually.bindR hcall fun s2 h => ?_
  obtain ⟨hpc2, hsp2, hU, hdf2⟩ := h
  obtain ⟨hcp, hso, hk2, hsv⟩ := ProverAsm.Witness.X64.Tramp.Copied.of_memcpy hU (by rw [hsi, hdx]; exact smp) (by
    rw [hdi, hdx]
    exact fun j hj h' => loff j hj (stkS _ (BarFix.toRet h')))
  rw [hdi, hsi, hdx] at hcp
  rw [hdi, hdx] at hso
  -- memory over the row
  have hall : SameOutside st.data.dmem s2.data.dmem fun p =>
      InRange (s + BitVec.ofNat 64 (i * (8 * n))) (8 * n) p ∨ InRange (b - BitVec.ofNat 64 S) (S + 8) p := fun p hp =>
    (hso p fun h' => hp (h'.imp_right fun h' => stkS p (BarFix.toRet h'))).trans (e1 p fun h' => hp (.inr h'))
  have hframe : ∀ o, 8 ≤ o → o < 520 →
      s2.data.dmem.get? (b + BitVec.ofNat 64 o) = f.get? (b + BitVec.ofNat 64 o) := fun o h8 ho => by
    refine (hall _ fun h' => ?_).trans (A.frame o h8 ho)
    rcases h' with h' | h'
    · exact (E.sacc _ (hin _ h')).2 (E.stk _ (stk_frame b S ho))
    · have e := NativeRustcX64.Sym.toNat_add_ofNat b o (by omega)
      have e' := ProverAsm.Commit.X64.toNat_sub_ofNat h1
      rw [NativeRustcX64.Sym.inRange_iff (by omega), e, e'] at h'
      omega
  -- after the call
  have hsp3 : reg s2.data .rsp = b + 8#64 := hsp2.trans (by rw [hsp])
  have hs14 : reg s2.data .r14 = BitVec.ofNat 64 n := (hsv .r14 rfl).trans h14
  have hsbp : reg s2.data .rbp = BitVec.ofNat 64 (n * (R - (i + 1))) := (hsv .rbp rfl).trans hbp
  have hsbx : reg s2.data .rbx = BitVec.ofNat 64 (8 * n) := (hsv .rbx rfl).trans hbx
  have hs13 : reg s2.data .r13 = s + BitVec.ofNat 64 (i * (8 * n)) :=
    (hsv .r13 rfl).trans ((hm.regs .r13 _ g3).trans A.r13)
  have hs15 : reg s2.data .r15 = x + BitVec.ofNat 64 (i * I) :=
    (hsv .r15 rfl).trans ((hm.regs .r15 _ g4).trans A.r15)
  have hs12 : reg s2.data .r12 = (Kraken.label! "memcpy").toBitVec :=
    (hsv .r12 rfl).trans ((hm.regs .r12 _ g2).trans A.r12)
  have hfm2 : Mapped s2.data.dmem b 520 := fun j hj => hk2 _ (hk1 _ (hfm j hj))
  have hwf2 : (envGW b s2.data 0#64).WFRo := envGW_wf hfm2 h2
  have hm2 : Match (envGW b s2.data 0#64) sHeadC s2.data :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨hsp3, trivial⟩ trivial trivial trivial
  have v40 := word s2.data 0#64 40 _ (by decide) (by decide) hframe hI
  have hle : n * (R - (i + 1)) < 2 ^ 64 := by
    have : n * (R - (i + 1)) ≤ n * R := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have e : R * (8 * n) = 8 * (n * R) := by rw [Nat.mul_left_comm, Nat.mul_comm R n]
    omega
  have hcond : cMoreW.eval (envGW b s2.data 0#64) = true ↔ i + 1 < R := by
    have e : cMoreW.eval (envGW b s2.data 0#64) = ((low .W64 (reg s2.data .r14)).ult (low .W64 (reg s2.data .rbp)) ||
      low .W64 (reg s2.data .r14) == low .W64 (reg s2.data .rbp)) := rfl
    rw [e, le_test (m := n) (n := R - (i + 1)) hn0 (by omega) hle hs14 hsbp]
    omega
  have fin : ∀ s3 : MachineState, Match (envGW b s2.data 0#64) S2 s3.data →
      GRow d0 f x s b R n I S (i + 1) s3.data := fun s3 hm3 => by
    have hd3 : ∀ p, s3.data.dmem.get? p = s2.data.dmem.get? p := fun p => by
      by_cases hin3 : InRange b 520 p
      · rw [← BarFix.at_off b p]
        exact keep_byte hm3 (r := 0) (b := b) (n := 520) rfl (ws := []) (slots_get hs2).2.2 hin3
          fun ab hab => absurd hab List.not_mem_nil
      · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm3 hwf2 gz fun r hr a m hb h' => ?_
        obtain rfl := List.mem_singleton.mp hr
        have hb0 : (envGW b s2.data 0#64).regions[0]? = some (b, 520) := rfl
        rw [hb0] at hb
        cases hb
        exact hin3 h'
    refine ⟨hm3.regs .rsp _ r1, (hm3.regs .r13 _ r4).trans ?_, (hm3.regs .r15 _ r5).trans ?_,
      (hm3.regs .rbp _ r3).trans hsbp, (hm3.regs .r12 _ r2).trans hs12, hm3.df.trans hdf2,
      fun o h8 ho => (hd3 _).trans (hframe o h8 ho), ?_⟩
    · show BinOp.apply .add .W64 (reg s2.data .rbx) (reg s2.data .r13) = _
      rw [ProverX64V3Clmul.Trace.add_apply, hsbx, hs13, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, q1]
    · show BinOp.apply .add .W64 ((envGW b s2.data 0#64).load 0 40 8) (reg s2.data .r15) = _
      rw [ProverX64V3Clmul.Trace.add_apply, v40, ProverX64V3Clmul.Trace.ofNat_toNat', hs15, BitVec.add_comm,
        BitVec.add_assoc, ← BitVec.ofNat_add, show i * I + I = (i + 1) * I from (Nat.succ_mul i I).symm]
    · refine A.mem.next E hi (fun j hj => ?_) (fun p hp => (hd3 p).trans (hall p hp)) fun p hp => ?_
      · rw [hd3, hcp j hj]
        exact e1 _ fun h' => (E.racc i hi _ (rin j hj)).2.1 (E.stk _ (call_in h'))
      · rw [hd3]
        exact hk2 p (hk1 p hp)
  refine (toRun (walk_thenAcc hk hw2 hwf2 ⟨trivial, trivial, trivial⟩
    (fun r a m hb j hj => (envGW_acc E r a m hb j hj).1) (fun r a m hb _ j hj => (envGW_acc E r a m hb j hj).2)
    (hpc2.trans hret) hm2 ⟨?_, ?_, trivial⟩))
  · rintro s3 ⟨hm3, hcs, hpc3⟩
    have hlt := hcond.mp hcs.1
    exact .done _ ⟨fin s3 hm3, fun _ => hpc3, fun h' => absurd hlt (by omega)⟩
  · rintro s3 ⟨hm3, hcs, hpc3⟩
    have hcs' : cMoreW.eval (envGW b s2.data 0#64) = false := hcs.1
    exact .done _ ⟨fin s3 hm3, fun h' => absurd (hcs'.symm.trans (hcond.mpr h')) Bool.false_ne_true, fun _ => hpc3⟩

/-- **The loop that gathers the rows**, from its row `i` to its end (511). -/
theorem gather_rows (hS : rt.budget ≤ S) (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (E : GatherEnv d0 x s b R n I S Stk Rd Wr) (hw : WordAt f (b + BitVec.ofNat 64 24) 8 n)
    (hI : WordAt f (b + BitVec.ofNat 64 40) 8 (BitVec.ofNat 64 I).toNat) :
    ∀ (r i : Nat) (st : MachineState), i + (r + 1) = R → st.pc = Host.addrOf (k + 497) →
      GRow d0 f x s b R n I S i st.data →
      Eventually (RunStepIn Host.exe rt.loose Rd Wr)
        (fun s' => s'.pc = Host.addrOf (k + 511) ∧ GRow d0 f x s b R n I S R s'.data) st
  | 0, i, st, hr, hpc, A => by
    refine (gather_turn hS hk E hw hI (by omega) hpc A).monoR fun s' ⟨A', _, h⟩ => ⟨h (by omega), ?_⟩
    rwa [show i + 1 = R by omega] at A'
  | r + 1, i, st, hr, hpc, A => (gather_turn hS hk E hw hI (by omega) hpc A).bindR fun s' ⟨A', h, _⟩ =>
      gather_rows hS hk E hw hI r (i + 1) s' (by omega) (h (by omega)) A'

end

end

#guard_axioms gather_rows

end ProverX64V3Clmul.Ntt.GatheredRun
