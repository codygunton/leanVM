module

public import ProverAsm.Runtime.X64.Eprint.WriteAll
public import Bridge.ProverX64V3Clmul.Code.Runtime.StderrWriteStr
import ProverAsm.Heavy
import all ProverAsm.Runtime.X64.Eprint.WriteStrWalks

/-!
# `Adapter<StderrLock>::write_str`

`write_str` takes the borrow flag of `stderr`, writes the text with `write_all`, and gives the flag back. `EBADF` counts as a success; for
another error it puts the error into the writer and AL is `1`. `writeStr_through` says so for the ends of `Keeps` (`WriterPost`).
-/

namespace ProverAsm.Runtime.Eprint

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 ProverAsm.Runtime.Eprint.Wr
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

namespace WriteStr

open ProverX64V3Clmul.Runtime.StderrWriteStr (code jumpTargets)

public section

variable [Host] {rt : Runtime} {S S0 : Nat} {σ0 σ : RtState} {a e : BitVec 64} {m0 : MachineData} {k : Nat}

/-- The words on the frame. -/
@[expose] def svs (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(16, reg m0 .rbx), (24, reg m0 .r14), (32, reg m0 .r15), (40, reg m0 .rbp), (48, (retOf m0).toBitVec)]

omit [Host] in
private theorem svs_le : ∀ q ∈ svs m0, q.1 ≤ 48 ∧ 8 ≤ q.1 := fun q hq ↦ by
  simp only [svs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega

omit [Host] in
/-- std's error for an `errno`: its low half is `2`, its high half the `errno`. -/
private theorem os_low (x : BitVec 64) : (x <<< 32 ||| 2#64).setWidth 32 = 2#32 ∧ ((x <<< 32 ||| 2#64) >>> 32).setWidth 32 = x.setWidth 32 := by
  constructor
  · have h : (x <<< 32).setWidth 32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have : x.toNat * 2 ^ 32 % 2 ^ 64 % 2 ^ 32 = 0 := by omega
      exact this
    rw [BitVec.setWidth_or, h]
    decide
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h2 : (2#64).getLsbD (32 + i) = false := by
      rw [BitVec.getLsbD_ofNat]
      have : Nat.testBit 2 (32 + i) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 32 i)))
      rw [this, Bool.and_false]
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, h2, hi, decide_true, Bool.true_and,
      Bool.or_false, show 32 + i < 64 by omega, show ¬ 32 + i < 32 by omega, decide_false, Bool.not_false, Nat.add_sub_cancel_left]

omit [Host] in
private theorem low3 [Kraken.Labels] {env : Env} {r : Reg64} (h : ((Sym.reg r).eval env).setWidth 32 = 2#32) :
    (Sym.bin .and .W32 (.un .trunc .W32 (.reg r)) (.lit 3)).eval env = 2#64 := by
  show (((((((Sym.reg r).eval env).setWidth 32).setWidth 64).setWidth 32) &&& (3#64).setWidth 32).setWidth 64 : BitVec 64) = _
  rw [h]
  decide

/-- The regions that the walks read: the writer's word and `stderr`'s. -/
@[expose] def rsR (a x : BitVec 64) : List (BitVec 64 × Nat) := [(a, 8), (x, 8)]

/-- The writer's words, as the walks know them. -/
private theorem known {σ : RtState} {m : MachineData} {sv : List (Nat × BitVec 64)} (H : WriterBase rt S σ0 a m0) (h : St 48 sv rt S σ0 a m0 σ m)
    {x : BitVec 64} (l1 : WordAt m0.dmem a 8 x.toNat) (l2 : WordAt m0.dmem x 8 (addrOf stderrLabel).toNat)
    (l3 : ∀ i < 8, Unwritten σ0 S (writerRegions a) m0 (a + BitVec.ofNat 64 i) ∧ Unwritten σ0 S (writerRegions a) m0 (x + BitVec.ofNat 64 i))
    (he : WordAt m.dmem (a + 8#64) 8 0) {v : Nat} (hb : WordAt m.dmem (addrOf stderrLabel + 16#64) 8 (BitVec.ofNat 64 v).toNat)
    {vs : Nat → BitVec 64} {ret : BitVec 64} :
    AllOf (fun w : Write ↦ ∀ i < w.n, m.dmem.get? ((envS 48 m0 (writerRegions a) (rsR a x) m vs ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (envS 48 m0 (writerRegions a) (rsR a x) m vs ret)) i))
      [⟨4, 0, 8, .ptr 5 0⟩, ⟨5, 0, 8, .ptr 2 (-16)⟩, ⟨1, 0, 8, .lit 0⟩, ⟨2, 0, 8, .lit v⟩] := by
  have hw : ∀ {p v : BitVec 64}, WordAt m.dmem p 8 v.toNat → ∀ i < 8, m.dmem.get? (p + BitVec.ofNat 64 (0 + i)) = some (byteOf v i) := fun {p v} hw ↦ by
    refine WordAt.bytes (x := v) ?_
    rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero _]
    exact hw
  have hT : addrOf stderrLabel + 16#64 + BitVec.ofInt 64 (-16) = addrOf stderrLabel := by
    rw [BitVec.add_assoc, show (16#64 + BitVec.ofInt 64 (-16) : BitVec 64) = 0#64 by decide, BitVec.add_zero]
  have h1 := hw (p := a) (v := x + BitVec.ofInt 64 0) (by
    rw [show x + BitVec.ofInt 64 0 = x from BitVec.add_zero _]
    exact H.read_word h.run l1 fun i hi ↦ (l3 i hi).1)
  have h2 := hw (p := x) (v := addrOf stderrLabel + 16#64 + BitVec.ofInt 64 (-16)) (by
    rw [hT]
    exact H.read_word h.run l2 fun i hi ↦ (l3 i hi).2)
  have h3 := hw (p := a + 8#64) (v := 0#64) he
  have h4 := hw hb
  exact ⟨h1, h2, h3, h4, trivial⟩

/-- The writer's addresses, as the walks name them. -/
private theorem names {m : MachineData} {r : Reg64} (hr : reg m r = a) {x : BitVec 64} {vs : Nat → BitVec 64} {ret : BitVec 64} :
    AllOf (fun p : Sym × Nat × Int ↦ p.1.eval (envS 48 m0 (writerRegions a) (rsR a x) m vs ret) =
      (envS 48 m0 (writerRegions a) (rsR a x) m vs ret).base p.2.1 + BitVec.ofInt 64 p.2.2)
      [(.reg r, 4, 0), (.bin .add .W64 (.reg r) (.lit 8), 1, 0)] := by
  refine ⟨hr.trans (BitVec.add_zero _).symm, ?_, trivial⟩
  beta_reduce
  rw [add64]
  show reg m r + 8#64 = a + 8#64 + 0#64
  rw [hr, BitVec.add_zero]

private theorem reads {σ : RtState} {m : MachineData} {sv : List (Nat × BitVec 64)} (h : St 48 sv rt S σ0 a m0 σ m) {x : BitVec 64}
    (hn : NoWrap a 8 ∧ NoWrap x 8)
    (l3 : ∀ i < 8, Unwritten σ0 S (writerRegions a) m0 (a + BitVec.ofNat 64 i) ∧ Unwritten σ0 S (writerRegions a) m0 (x + BitVec.ofNat 64 i)) :
    ∀ r ∈ rsR a x, ReadAt S a m0 m r := fun r hr ↦ by
  simp only [rsR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact WriterBase.read_text h.run (by decide) ⟨hn.1, fun i hi ↦ (l3 i hi).1⟩
  · exact WriterBase.read_text h.run (by decide) ⟨hn.2, fun i hi ↦ (l3 i hi).2⟩

/-- `OS_FUNCTIONS` is none of the first two regions. -/
private theorem no_os (H : WriterBase rt S σ0 a m0) {i : Nat} (hi : i < 2) (r : BitVec 64 × Nat) (h : (writerRegions a)[i]? = some r) :
    r ≠ (addrOf hrkOsFunctions, 8) := by
  have hn := H.wraps
  have hs : ∀ {p : BitVec 64}, NoWrap p 8 → ¬ Apart p 8 p 8 := fun {p} hp ha ↦
    not_inRange_of_apart hp hp ha (p := p + BitVec.ofNat 64 0) (inRange_at hp (by decide)) (inRange_at hp (by decide))
  rcases i with _ | _ | i
  · cases h
    exact fun h ↦ hs hn.2.2 (by have := H.aparts.2.1; rwa [show a + 8#64 = _ from congrArg Prod.fst h] at this)
  · cases h
    exact fun h ↦ hs hn.2.2 (by have := H.aparts.2.2; rwa [show addrOf stderrLabel + 16#64 = _ from congrArg Prod.fst h] at this)
  · omega

/-- **After `write_all`**: the flag given back, and the error in the writer. -/
private theorem from14 {E : Kept → MachineState → Prop} {F : Kept} (H : WriterBase rt S σ0 a m0) (hS : 48 ≤ S)
    (hp : NativeRustcX64.Placed code k)
    (hret : ∀ r, BackFrom m0 r → WriterPost rt S σ0 e a F m0 r.data → Eventually (step1 Host.exe) (E F) r) {σ : RtState} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 14)) (h : St 48 (svs m0) rt S σ0 a m0 σ st.data) (hsp : reg st.data .rsp = base 48 m0 + 8#64)
    (hbx : reg st.data .rbx = a) (h15 : reg st.data .r15 = addrOf stderrLabel) (h12 : reg st.data .r12 = reg m0 .r12)
    (h13 : reg st.data .r13 = reg m0 .r13) (he : WordAt st.data.dmem (a + 8#64) 8 0)
    (hb : WordAt st.data.dmem (addrOf stderrLabel + 16#64) 8 (BitVec.ofNat 64 18446744073709551615).toNat)
    (hx : reg st.data .rax = 0#64 ∨ (∃ x : BitVec 64, reg st.data .rax = x <<< 32 ||| 2#64 ∧ FailedOs e (x.setWidth 32).toNat F) ∨
      reg st.data .rax = addrOf writeZeroLabel ∧ WroteNone F) : Eventually (step1 Host.exe) (E F) st := by
  obtain ⟨x, l1, l2, hn, l3⟩ := H.lock
  have hrs := reads h hn l3
  have hsub : (writerRegions a).Sublist (writerRegions a) := List.Sublist.refl _
  have hT : addrOf stderrLabel + 16#64 + BitVec.ofInt 64 (-16) = addrOf stderrLabel := by
    rw [BitVec.add_assoc, show (16#64 + BitVec.ofInt 64 (-16) : BitVec 64) = 0#64 by decide, BitVec.add_zero]
  have hwl : ∀ i ∈ [0, 1], i < 2 := by decide
  have hwf := H.envS_wf hS h hsub hrs (vs := fun _ ↦ 0) (ret := (Host.addrOf (k + 0)).toBitVec)
  refine H.walk (fl := [(0, 8)]) (ws := writerRegions a) (rs := rsR a x) (wl := [0, 1]) hS (by decide) h hp w14 hpc hsub hrs
    (fun _ ↦ 0) 0 rfl (fun i hi ↦ Nat.lt_succ_of_lt (hwl i hi)) (by decide +kernel) rfl ⟨hsp, h15.trans hT.symm, trivial⟩ trivial trivial
    (names hbx) (known H h l1 l2 l3 he hb) fun lf hlf st1 h1 hs hr ↦ ?_
  have hr' := hr (H.step_os hS (by decide) hs hsub fun i hi ↦ no_os H (hwl i hi))
  have hst := H.step (sv' := []) hS (by decide) h hsub hr' (h1.1.df.trans h.df) nofun
  have hz0 : ∀ {p : BitVec 64}, p + BitVec.ofNat 64 0 = p := BitVec.add_zero _
  -- what both leaves' states have
  have pop : ∀ {S1 : SState}, Match (envS 48 m0 (writerRegions a) (rsR a x) st.data (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec) S1 st1.data →
      S1.reg .rbx = some (.load 0 16 8) ∧ S1.reg .r14 = some (.load 0 24 8) ∧ S1.reg .r15 = some (.load 0 32 8) ∧
        S1.reg .rbp = some (.load 0 40 8) ∧ S1.reg .r12 = some (.reg .r12) ∧ S1.reg .r13 = some (.reg .r13) →
      ∀ r, calleeSaved r = true → st1.data.regs.get64 r = m0.regs.get64 r := fun {S1} hm h2 r hr ↦ by
    cases r <;> cases hr
    · exact (hm.regs .rbx _ h2.1).trans (h.load (q := (16, reg m0 .rbx)) (by simp [svs]))
    · exact (hm.regs .rbp _ h2.2.2.2.1).trans (h.load (q := (40, reg m0 .rbp)) (by simp [svs]))
    · exact (hm.regs .r12 _ h2.2.2.2.2.1).trans h12
    · exact (hm.regs .r13 _ h2.2.2.2.2.2).trans h13
    · exact (hm.regs .r14 _ h2.2.1).trans (h.load (q := (24, reg m0 .r14)) (by simp [svs]))
    · exact (hm.regs .r15 _ h2.2.2.1).trans (h.load (q := (32, reg m0 .r15)) (by simp [svs]))
  have wr : ∀ {S1 : SState}, Match (envS 48 m0 (writerRegions a) (rsR a x) st.data (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec) S1 st1.data →
      ∀ {r : Nat} {p : BitVec 64} {v : Sym}, (envS 48 m0 (writerRegions a) (rsR a x) st.data (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec).regions[r]? = some (p, 8) →
        (∀ i < 8, findWrite r (0 + i) S1.mem = some (v, i)) → WordAt st1.data.dmem p 8
          (v.eval (envS 48 m0 (writerRegions a) (rsR a x) st.data (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec)).toNat := fun {S1} hm {r p v} hp hw ↦ by
    have := word_written hm (r := r) (o := 0) (n := 8) hp (by decide) hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    rwa [hz0] at this
  -- the return without an error
  have ok : ∀ lf : Leaf, lf.S = w14.S0 → lf.stop = .ret (.load 0 48 8) →
      lf.Holds (envS 48 m0 (writerRegions a) (rsR a x) st.data (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec) k st1 →
        Eventually (step1 Host.exe) (E F) st1 := fun lf h2 h3 h1 ↦ by
    have hm := h1.1
    rw [h2] at hm
    have he' : WordAt st1.data.dmem (a + 8#64) 8 0 := he.of_off
      (hm.sameOutside_within hwf (lim := [(2, 0, 8)]) (by decide +kernel)) fun i hi ⟨q, hq, b, sz, hb', h4, h5⟩ ↦ by
        obtain rfl := List.mem_singleton.mp hq
        cases hb'
        exact not_inRange_of_apart H.wraps.1 H.wraps.2.1 H.aparts.1 (inRange_at H.wraps.1 hi) ((Sym.inRange_iff H.wraps.2.1).mpr ⟨by omega, by omega⟩)
    refine hret st1 (h.back h1 (by rw [h2]; rfl) h3 (by simp [svs])) (WriterBase.post hst.run (pop hm ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) hst.df
      (wr hm (r := 2) (v := .lit 0) rfl (by decide +kernel)) (.inl ⟨?_, he'⟩))
    rw [show reg st1.data .rax = _ from hm.regs .rax _ rfl]
    rfl
  -- the return with an error
  have bad : ∀ lf : Leaf, lf.S = w14.S1 → lf.stop = .ret (.load 0 48 8) →
      lf.Holds (envS 48 m0 (writerRegions a) (rsR a x) st.data (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec) k st1 → reg st.data .rax ≠ 0#64 →
        FailedWrite e F → Eventually (step1 Host.exe) (E F) st1 := fun lf h2 h3 h1 hne hf ↦ by
    have hm := h1.1
    rw [h2] at hm
    refine hret st1 (h.back h1 (by rw [h2]; rfl) h3 (by simp [svs])) (WriterBase.post hst.run (pop hm ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) hst.df
      (wr hm (r := 2) (v := .lit 0) rfl (by decide +kernel)) (.inr ⟨?_, ⟨_, hne, wr hm (r := 1) (v := .reg .rax) rfl (by decide +kernel)⟩, hf⟩))
    rw [show reg st1.data .rax = 1#64 from hm.regs .rax _ rfl]
    decide
  have ax0 : (Sym.bin .and .W64 (.reg .rax) (.reg .rax)).eval (envS 48 m0 (writerRegions a) (rsR a x) st.data (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec) =
      reg st.data .rax := and64
  have fl : (∀ x : BitVec 64, reg st.data .rax = x <<< 32 ||| 2#64 → x.setWidth 32 ≠ 9#32) → reg st.data .rax ≠ 0#64 → FailedWrite e F := fun h2 h3 ↦ by
    rcases hx with hx | ⟨y, hy, c, r, h4, h5, h6, h7, h8⟩ | ⟨-, c, r, h4, h5, h6, h7⟩
    · exact absurd hx h3
    · refine ⟨c, r, h4, h5, .inl ⟨h6, by rw [h7]; exact h8, fun h9 ↦ h2 y hy (BitVec.eq_of_toNat_eq (h7.symm.trans h9))⟩⟩
    · exact ⟨c, r, h4, h5, .inr ⟨h6, h7⟩⟩
  have lw : ∀ y : BitVec 64, reg st.data .rax = y <<< 32 ||| 2#64 → (Sym.bin .and .W32 (.un .trunc .W32 (.reg .rax)) (.lit 3)).eval
      (envS 48 m0 (writerRegions a) (rsR a x) st.data (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec) = 2#64 := fun y hy ↦
    low3 (by rw [show (Sym.reg .rax).eval _ = reg st.data .rax from rfl, hy]; exact (os_low y).1)
  have nz : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval
      (envS 48 m0 (writerRegions a) (rsR a x) st.data (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec) = b → b = false → reg st.data .rax ≠ 0#64 := fun h2 h3 ↦ by
    subst h3
    rw [eq64, ax0, decide_eq_false_iff_not] at h2
    exact h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl | rfl
  · exact ok _ rfl rfl h1
  · have hne := nz h1.2.1.2.1 rfl
    refine bad _ rfl rfl h1 hne (fl (fun y hy ↦ ?_) hne)
    have h2 := h1.2.1.1
    beta_reduce at h2
    rw [ult64, lw y hy, decide_eq_true_eq] at h2
    exact absurd h2 (Nat.lt_irrefl _)
  · have hne := nz h1.2.1.2.2.1 rfl
    refine bad _ rfl rfl h1 hne (fl (fun y hy ↦ ?_) hne)
    have h2 := eval_of_not_true h1.2.1.1
    have h3 : (((Sym.bin .and .W32 (.un .trunc .W32 (.reg .rax)) (.lit 3)).eval
      (envS 48 m0 (writerRegions a) (rsR a x) st.data (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec)).setWidth 32 == (2#64).setWidth 32) = false := h2
    rw [lw y hy] at h3
    exact absurd h3 (by decide)
  · have hne := nz h1.2.1.2.2.2.1 rfl
    refine bad _ rfl rfl h1 hne (fl (fun y hy h9 ↦ ?_) hne)
    have h2 := eval_of_not_true h1.2.1.1
    have h3 : (((Sym.bin .shr .W64 (.reg .rax) (.lit 32)).eval
      (envS 48 m0 (writerRegions a) (rsR a x) st.data (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec)).setWidth 32 == (9#64).setWidth 32) = false := h2
    rw [shr32, show (Sym.reg .rax).eval _ = reg st.data .rax from rfl, hy, (os_low y).2, h9] at h3
    exact absurd h3 (by decide)
  · exact ok _ rfl rfl h1

end

end WriteStr

public section

/-- `Adapter<StderrLock>::write_str` is `adapterWriteStr`, the word at `24` in its table. -/
theorem writeStr_through [Host] {rt : Runtime} {S S0 k ka ki : Nat} {σ : RtState} {a e : BitVec 64} {Cm : Hrk.CallRel} {U : AskRel}
    {I : RtState → DataMem → Nat → Prop} {top : Nat} {E D : Nat → Kept → MachineState → Prop} (K : Keeps rt Cm U I e top E D)
    (W : WriteCalls rt Cm U S0 e) (hz : WriterImage) (hS : 112 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.StderrWriteStr.code k)
    (ha : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.StderrWriteAll.code ka)
    (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) :
    Through E adapterWriteStr (fun m ↦ WriterAt rt S σ a m ∧ (rspOf m).toNat ≤ top ∧ reg m .rdi = a ∧
      TextAt σ S a m (reg m .rsi) (reg m .rdx).toNat) (WriterPost rt S σ e a) := fun m ⟨HA, htop, hdi, hbuf⟩ n F hret ↦ by
  have H := HA.toWriterBase
  have hS' : 48 ≤ S := by omega
  obtain ⟨x, l1, l2, hn, l3⟩ := H.lock
  have h0 := H.start hS'
  have hrs := WriteStr.reads h0 hn l3
  have hsub : (writerRegions a).Sublist (writerRegions a) := List.Sublist.refl _
  have hT : addrOf stderrLabel + 16#64 + BitVec.ofInt 64 (-16) = addrOf stderrLabel := by
    rw [BitVec.add_assoc, show (16#64 + BitVec.ofInt 64 (-16) : BitVec 64) = 0#64 by decide, BitVec.add_zero]
  have hwl : ∀ i ∈ [1], i < 2 := by decide
  rw [show Kraken.label! adapterWriteStr = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  refine H.walk (st := ⟨m, Host.addrOf (k + 0)⟩) (fl := [(0, 48)]) (ws := writerRegions a) (rs := WriteStr.rsR a x) (wl := [1]) hS' (by decide) h0 hp
    WriteStr.w0 rfl hsub hrs (fun _ ↦ 0) 14 rfl (fun i hi ↦ Nat.lt_succ_of_lt (hwl i hi)) (by decide +kernel) rfl ⟨by
      show rspOf m = rspOf m - 48#64 + 48#64
      rw [BitVec.sub_add_cancel], trivial⟩ trivial trivial
    (WriteStr.names hdi) (WriteStr.known H h0 l1 l2 l3 HA.error (v := 0) HA.borrow) fun lf hlf st1 h1 hs hr ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have hr' := hr (H.step_os hS' (by decide) hs hsub fun i hi ↦ WriteStr.no_os H (hwl i hi))
  have w1 : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 56 → (∀ i < 8, findWrite 0 (o + i) WriteStr.w0.S0.mem = some (.reg r, i)) →
      WordAt st1.data.dmem (base 48 m + BitVec.ofNat 64 o) 8 (reg m r).toNat := fun o r ho hw ↦
    word_written h1.1 (r := 0) (o := o) (n := 8) (b := base 48 m) (sz := 56) rfl ho hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have hst : St 48 (WriteStr.svs m) rt S σ a m σ st1.data := H.step hS' (by decide) h0 hsub hr' (h1.1.df.trans h0.df) fun q hq ↦ by
    simp only [WriteStr.svs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact .inr (w1 16 .rbx (by decide) (by decide +kernel))
    · exact .inr (w1 24 .r14 (by decide) (by decide +kernel))
    · exact .inr (w1 32 .r15 (by decide) (by decide +kernel))
    · exact .inr (w1 40 .rbp (by decide) (by decide +kernel))
    · exact .inl ⟨.head _, above (Nat.le_refl _), Nat.le_refl _⟩
  have hsp : reg st1.data .rsp = base 48 m := (h1.1.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hS2 : 48 + (64 + S0) ≤ S := by omega
  have he : WordAt st1.data.dmem (a + 8#64) 8 0 := H.region_word hS' (by decide) h0 hsub hr' (r := (a + 8#64, 8)) (.head _) (fun i hi r' h ↦ by
    obtain rfl := List.mem_singleton.mp hi
    cases h
    exact H.aparts.1) HA.error
  have hb : WordAt st1.data.dmem (addrOf stderrLabel + 16#64) 8 (BitVec.ofNat 64 18446744073709551615).toNat := by
    have := word_written h1.1 (r := 2) (o := 0) (n := 8) (b := addrOf stderrLabel + 16#64) (sz := 8) (v := .lit 18446744073709551615) rfl (by decide)
      (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    rwa [show addrOf stderrLabel + 16#64 + BitVec.ofNat 64 0 = addrOf stderrLabel + 16#64 from BitVec.add_zero _] at this
  have hsp1 : (rspOf st1.data).toNat = (rspOf m).toNat - 48 := by
    rw [show rspOf st1.data = _ from hsp]
    exact toNat_sub_of_le (Nat.le_trans hS' H.call.1.1.1)
  have hsi : reg st1.data .rsi = reg m .rsi := h1.1.regs .rsi _ rfl
  have hdx : reg st1.data .rdx = reg m .rdx := h1.1.regs .rdx _ rfl
  rw [show st1 = ⟨st1.data, Kraken.label! stderrWriteAll⟩ by rw [← h1.2.2.1]]
  refine writeAll_through K W hz (Nat.le_refl _) ha hi st1.data ⟨H.callee hS2 (by decide) hst.run hsp hst.df, by omega, by
    rw [hsi, hdx]
    exact H.callee_text hS2 hst.run hsp hbuf⟩ n F fun n1 F1 r hF hr1 hq ↦ ?_
  obtain ⟨⟨σ', q1, q2, q3, q4⟩, q5, q6, q7, q8⟩ := hq
  have hst2 := H.called hS2 hst hsp (fun _ h ↦ h) q1 q2 q3 q4 q6 q5 fun q hq ↦ (WriteStr.svs_le q hq).1
  have hreg := q1.1.1
  exact WriteStr.from14 H hS' hp (fun r' ↦ hret n1 F1 r' hF) (hr1.1.trans h1.2.2.2) hst2
    (by rw [show reg r.data .rsp = _ from hr1.2, show rspOf st1.data = _ from hsp]) ((hreg .rbx rfl).trans ((h1.1.regs .rbx _ rfl).trans hdi))
    ((hreg .r15 rfl).trans ((h1.1.regs .r15 _ rfl).trans hT)) ((hreg .r12 rfl).trans (h1.1.regs .r12 _ rfl))
    ((hreg .r13 rfl).trans (h1.1.regs .r13 _ rfl)) (q7.1 _ he) (q7.2 _ hb) q8

end

#guard_axioms writeStr_through

end ProverAsm.Runtime.Eprint
