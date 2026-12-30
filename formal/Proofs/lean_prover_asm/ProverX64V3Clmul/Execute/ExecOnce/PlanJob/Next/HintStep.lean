module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.HashVals

/-!
# `next` (x86-64): the hint

`s_hint` (`4`): a hint that pops no stream returns `u32::MAX`, the flag set if it prints; else the hash of its stream's name starts.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

public section

theorem tag_pure : ∀ t < 16, CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (BitVec.ofNat 64 t) (BitVec.ofNat 64 18446744073709551614))
    (BitVec.ofNat 64 6) = decide (t = 6 ∨ t = 7) := by decide

theorem flag_pure : ∀ t < 16, ∀ b : Bool, (BinOp.apply .or .W8 (BitVec.ofNat 64 b.toNat) (BinOp.apply .merge .W8 (BitVec.ofNat 64 t)
    (if CmpOp.apply .eq .W32 (BitVec.ofNat 64 t) (BitVec.ofNat 64 15) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))).toNat =
      (b || decide (t = 15)).toNat := by decide

theorem tag_facts (x : RHint) : WalkMem.hintTag x < 16 ∧ x.streamName.isSome = decide (WalkMem.hintTag x = 6 ∨ WalkMem.hintTag x = 7) ∧
    x.isPrint = decide (WalkMem.hintTag x = 15) := by
  cases x <;> exact ⟨by simp only [WalkMem.hintTag]; decide, rfl, rfl⟩

section
variable [Kraken.Labels] {E : Env}

/-- The tags of the witness hints. -/
theorem tag_cond {x : RHint} (h : E.load 7 0 4 = BitVec.ofNat 64 (WalkMem.hintTag x)) :
    (SBool.cmp .eq .W32 (.bin .and .W32 (.load 7 0 4) (.lit 18446744073709551614)) (.lit 6)).eval E = x.streamName.isSome := by
  simp only [SBool.eval, Sym.eval, h]
  rw [(tag_facts x).2.1]
  exact tag_pure _ (tag_facts x).1

/-- The flag's new byte. -/
theorem flag_eval {x : RHint} {b : Bool} (h : E.load 7 0 4 = BitVec.ofNat 64 (WalkMem.hintTag x))
    (h6 : E.load 6 0 1 = BitVec.ofNat 64 b.toNat) :
    ((Sym.bin .or .W8 (.load 6 0 1) (.bin .merge .W8 (.load 7 0 4) (.ite (.cmp .eq .W32 (.load 7 0 4) (.lit 15)) (.lit 1) (.lit 0)))).eval
      E).toNat = (b || x.isPrint).toNat := by
  simp only [SBool.eval, Sym.eval, h, h6]
  rw [(tag_facts x).2.2]
  exact flag_pure _ (tag_facts x).1 b

end

section
variable [Host] {c : NC} {k : Nat} {rt : Runtime} {cur : List Region} {g : Nat → BitVec 64} {st : MachineState}

/-- **What a hint's 40 bytes hold.** -/
theorem hint_words (he : c.Entry) (hph : PhA c cur g st.data) {i j : Nat} {x : RHint}
    (hh : HintP c g i j x) : (hint.envAt k g st.data).load 7 0 4 = BitVec.ofNat 64 (WalkMem.hintTag x) ∧
    ∀ s, x.streamName = some s → ∃ p : BitVec 64, (hint.envAt k g st.data).load 7 24 8 = p ∧
      (hint.envAt k g st.data).load 7 32 8 = BitVec.ofNat 64 s.utf8ByteSize ∧ s.utf8ByteSize < 2 ^ 64 ∧ ReadsIn c.N p s.utf8ByteSize ∧
      BytesAt c.m0.dmem p s.toUTF8.toList ∧ NoWrap p s.utf8ByteSize := by
  have hi : i - 1 < c.ls.length := by have := hh.i1; have := hh.ihi; have := hh.hi; omega
  obtain ⟨h0, hnw, -, -, -, -, hrd⟩ := list_facts he hi
  have hl : lenOf c.ls (i - 1) = c.ls[i - 1].1.length := by
    unfold lenOf
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hj : j < c.ls[i - 1].1.length := hl ▸ hh.jlt
  have hx : c.ls[i - 1].1[j] = x := by
    have := hh.hx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem?_eq_getElem hj] at this
    exact Option.some.inj this
  obtain ⟨htag, hname⟩ := (he.lists.2.2.2 _ hi).2.2.2.2 j hj
  have hrw : ∀ {o n v : Nat}, o + n ≤ 40 → WordAt c.m0.dmem (hintAddr c.hp (i - 1) j + BitVec.ofNat 64 o) n v →
      (hint.envAt k g st.data).load 7 o n = BitVec.ofNat 64 v := fun {o n v} ho hw ↦ load_word (by
    rw [base7 (B := hint) (gh := 29) (n := 40) (tl := []) rfl, hh.g29]
    refine hw.of_agree fun l hl' ↦ hph.reads he _ ?_
    unfold hintAddr
    rw [addr_add, addr_add]
    exact hrd _ (by rw [hl]; omega))
  refine ⟨hrw (o := 0) (by decide) (by rw [BitVec.add_zero, ← hx]; exact htag), fun s hs ↦ ?_⟩
  obtain ⟨p, w1, w2, hb, hn⟩ := hname s (hx ▸ hs)
  have w1' : WordAt c.m0.dmem (hintAddr c.hp (i - 1) j + BitVec.ofNat 64 24) 8 p.toNat := w1
  have w2' : WordAt c.m0.dmem (hintAddr c.hp (i - 1) j + BitVec.ofNat 64 32) 8 s.utf8ByteSize := by
    have := w2
    rw [BitVec.add_assoc] at this
    exact this
  refine ⟨p, ?_, hrw (by decide) w2', word_lt w2', he.nameOf _ hi j hj s (hx ▸ hs) p w1, hb, hn⟩
  rw [hrw (by decide) w1', BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A hint that pops no stream.** -/
theorem hint_other (he : c.Entry) (hA : c.x.At k cur hint (fact c cur 4) g st) (hph : PhA c cur g st.data) {i j : Nat} {x : RHint}
    (hh : HintP c g i j x) (hx : x.streamName = none) {st' : MachineState} (hm : Match (hint.envAt k g st.data) wHint.S0 st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (hint.envAt k g st.data))) : Ret c cur st' := by
  obtain ⟨r1, r2, r3, r4⟩ := ret_hint
  obtain ⟨h1, h2, h3⟩ := hA.exit hm hpc (lim := lim0 ++ [(6, 0, 1)]) r1
  have hw : writesWithin wHint.S0 (lim0 ++ [(6, 0, 1)]) = true := by
    simp only [exitOk, Bool.and_eq_true] at r1; exact r1.2
  have h6 := base_at (B := hint) (more := [(29, 40)]) rfl hph.base.bg k st.data (r := 6) (by decide) rfl
  have hst := hph.st he
  have hflag : WordAt st'.data.dmem c.a.pr 1 (c.printing || x.isPrint).toNat := by
    have := word_write hm h6 (o := 0) (n := 1) (by decide) (v := _) (fun i hi ↦ by
      rw [r2]
      obtain rfl : i = 0 := by omega
      rfl) (flag_eval (hint_words he hph hh).1 (load_word (by rw [Env.base_eq h6, BitVec.add_zero]; exact hst.flag)))
      (by cases c.printing || x.isPrint <;> decide)
    rwa [BitVec.add_zero] at this
  have hs : ∀ q, (c.x.Own q ∨ InWords cur q) → ¬ InRange c.base (frameSize + 8) q → ¬ InRange c.it 72 q → ¬ InRange c.a.pr 1 q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun q _ h1 h2 h3 ↦
    leafX hA (mA := [(29, 40)]) rfl hph.base.bg hm hw h1 h2 fun h ↦ h3 (inLim_one h6 (by decide) h)
  have hk := hm.kept_ro hA.at2.wf
  -- the bytes that the state's other facts read
  have hob : ∀ (j : Nat) (b : BitVec 64) (n : Nat), (baseList c)[j]? = some (b, n) → j ≠ 0 → j ≠ 1 → j ≠ 6 → ∀ q, InRange b n q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun j b n hb n0 n1 n6 q hq ↦ by
    refine hs q (.inl ?_) (obj_off he hb (j' := 0) rfl n0 (.inr (by decide)) hq) (obj_off he hb (j' := 1) rfl n1 (.inr (by decide)) hq)
      (obj_off he hb (j' := 6) rfl n6 (.inr (by decide)) hq)
    obtain ⟨o, ho, rfl⟩ := at_off hq
    exact ((base_clean he j b n hb).1.2.2 o ho).1
  have hpr : ∀ {q}, InRange c.a.pr 1 q → c.W q := fun h ↦ he.wr (c.a.pr, 1) (by simp [nextObjs]) _ h
  have hR : ∀ q, c.R q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    obtain ⟨h1, h2, h3, -⟩ := Seen.out he hph.held.own (.inl (.inl hq))
    exact hs q h1 h2 h3 fun h ↦ (he.fn.sep q (hpr h)).1 hq
  have hB : ∀ q, InWords cur q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    obtain ⟨h1, h2, h3, -⟩ := Seen.out he hph.held.own (.inr (.inr hq))
    obtain ⟨b, hb, hq⟩ := hq
    exact hs q h1 h2 h3 fun h ↦ (hph.held.own b hb).2.2 q hq (.inr (.inl (hpr h)))
  have hN : ∀ q, c.N q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hR q (he.names q hq)
  have hnw : ∀ b ∈ cur, NoWrap b.1 b.2 := fun b hb ↦ (hph.held.own b hb).2.1
  have hit := iter_next hA (mA := [(29, 40)]) rfl (by decide) hph.base.bg hh (d' := st'.data.dmem) fun q hq ↦
    hm.sameOutside_within hA.at2.wf (lim := [(6, 0, 1)]) (by rw [writesWithin, r2]; decide) q fun h ↦
      obj_off he (j := 1) rfl (j' := 6) rfl (by decide) (.inl (by decide)) hq (inLim_one h6 (by decide) h)
  have heq := hst.eq
  rw [heq] at hnw hB
  have hvec : VecP c st'.data.dmem c.h.hn c.names := hst.vec.agree (fun b hb ↦ hnw b (List.mem_append_left _ hb))
    (hob 5 _ _ rfl (by decide) (by decide) (by decide)) hN fun q hq ↦ hB q hq.left
  have htab := tbl_agree hst.tbl hst.rep (fun b hb ↦ hnw b (List.mem_append_right _ hb)) (hob 4 _ _ rfl (by decide) (by decide) (by decide))
    hN (fun q hq ↦ hB q hq.right) fun h0 q hq ↦ hR q ((he.empty h0).2 q hq)
  exact ⟨h1, h2, h3, ret_some hh (h' := c.h) (hm.df.trans hph.base.df) (.of_eq hph.eq) (hph.held.kept hk) (fun h ↦ ⟨rfl, h⟩) hit
    (numberOne_other hx) (hm.regs .rax (.lit 1) r3) (by rw [show reg st'.data .rdx = _ from hm.regs .rdx (.lit 4294967295) r4]; rfl)
    ⟨hvec.1, hvec.2.1, hvec.2.2, htab, hst.rep, hflag, hst.noDel⟩⟩

/-- **The hint** (`4`). -/
theorem s_hint (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 4) (fact c cur 4) g st) : Goal rt k c cur 4 g st := by
  replace hA : c.x.At k cur hint (fact c cur 4) g st := hA
  obtain ⟨hph, i, j, x, hh⟩ := hA.at2.p
  obtain ⟨htag, hname⟩ := hint_words he hph hh
  -- the name's hash starts
  have hsome : ∀ {b : Bool}, ((SBool.cmp .eq .W32 (.bin .and .W32 (.load 7 0 4) (.lit 18446744073709551614)) (.lit 6)).not).eval
      (hint.envAt k g st.data) = b → x.streamName.isSome = !b := fun h ↦ by
    rw [eval_not, tag_cond htag] at h
    rw [← h, Bool.not_not]
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 7 32 8) (.load 7 32 8)) (.lit 0)).eval (hint.envAt k g st.data) =
      decide ((hint.envAt k g st.data).load 7 32 8 = 0#64) := eval_isZero
  have hone : ((SBool.cmp .eq .W64 (.load 7 32 8) (.lit 1)).not).eval (hint.envAt k g st.data) =
      !decide ((hint.envAt k g st.data).load 7 32 8 = 1#64) := by rw [eval_not, eval_cmpEq]; rfl
  have hph' : ∀ {σ : List (Nat × Sym)} {S : SState} {st' : MachineState}, (∀ q ∈ σ, 31 ≤ q.1) →
      gOf σ (hint.envAt k g st.data) 31 = (hint.envAt k g st.data).load 7 24 8 →
      gOf σ (hint.envAt k g st.data) 32 = (hint.envAt k g st.data).load 7 32 8 → Match (hint.envAt k g st.data) S st'.data →
      writesWithin S lim0 = true → ∀ s, x.streamName = some s → HName c cur (gOf σ (hint.envAt k g st.data)) st'.data s := by
    intro σ S st' hσ e1 e2 hm hw s hs
    obtain ⟨p, l1, l2, hlt, h3, h4, h5⟩ := hname s hs
    have e1 := e1.trans l1
    exact ⟨hph.leaf hA (mA := [(29, 40)]) rfl hm hw (hph.base.bg.gOf (fun q hq ↦ Nat.le_trans (by decide) (hσ q hq)) rfl), i, j, x,
      hh.keep fun j _ hj ↦ gOf_lt hσ hj _, hs, hlt, e2.trans l2, e1 ▸ h3, e1 ▸ h4, e1 ▸ h5⟩
  -- a window of the name's bytes
  have hwin : ∀ {s : String} {n : Nat} {p : BitVec 64}, ReadsIn c.N p s.utf8ByteSize → NoWrap p s.utf8ByteSize → n ≤ s.utf8ByteSize →
      ReadsIn c.R p n ∧ NoWrap p n := fun h1 h2 h3 ↦
    ⟨fun o ho ↦ he.names _ (h1 o (Nat.lt_of_lt_of_le ho h3)), by unfold NoWrap at *; omega⟩
  refine hA.walk hp wHint ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hx := hsome hc.1
    exact .done _ (.inl (hint_other he hA hph hh (by simpa using hx) hm hpc))
  · -- an empty name
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hsome hc.2.1)
    obtain ⟨p, -, l2, hlt, -⟩ := hname s hs
    have h0 : s.utf8ByteSize = 0 := by
      have := hz.symm.trans hc.1
      rw [decide_eq_true_eq, l2] at this
      have := congrArg BitVec.toNat this
      rwa [toNat_of_ofNat rfl hlt] at this
    have hn := hph' (σ := σHashEmpty) (by decide) rfl rfl hm (edgeOk2_within ok_hint.1) s hs
    have hpc : st'.pc = Host.addrOf (k + hashed.i) := hpc
    refine Goal.to (j' := 7) (step0 (B := hashed) (P' := fact c cur 7) he rfl (by decide) rfl rfl hA hm hpc ok_hint.1 hn.1.base.bg
      hn.1.held.own ⟨s, hn, ?_⟩) μ_empty
    show BitVec.ofNat 64 255 = BitVec.ofNat 64 (hashAcc s s.utf8ByteSize ^^^ 0xff)
    rw [h0]
    unfold hashAcc
    rw [List.take_zero]
    rfl
  · -- two bytes or more
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hsome hc.2.2.1)
    obtain ⟨p, l1, l2, hlt, h3, h4, h5⟩ := hname s hs
    have h0 : s.utf8ByteSize ≠ 0 := fun h ↦ by
      have := hz.symm.trans hc.2.1
      rw [decide_eq_false_iff_not, l2, h] at this
      exact this rfl
    have h1 : s.utf8ByteSize ≠ 1 := fun h ↦ by
      have := hone.symm.trans hc.1
      rw [l2, h] at this
      exact absurd this (by decide)
    have hn := hph' (σ := σHashLoop) (by decide) rfl rfl hm (edgeOk2_within ok_hint.2.1) s hs
    have hpc : st'.pc = Host.addrOf (k + hashLoop.i) := hpc
    have e34 : gOf σHashLoop (hint.envAt k g st.data) 34 = p := l1
    have e35 : gOf σHashLoop (hint.envAt k g st.data) 35 = BitVec.ofNat 64 (s.utf8ByteSize / 2 * 2 - 0) := by
      show Sym.eval _ (.bin .and .W64 (.load 7 32 8) (.lit 18446744073709551614)) = _
      simp only [Sym.eval, l2]
      exact and_even
    obtain ⟨w1, w2⟩ := hwin (n := 2) h3 h5 (by omega)
    refine Goal.to (j' := 5) (step1 (B := hashLoop) (P' := fact c cur 5) he rfl (by decide) rfl (al := []) rfl hA hm hpc ok_hint.2.1
      hn.1.base.bg hn.1.held.own (by decide) (e34 ▸ win_read he w1 w2 (by decide) (by decide) (by decide))
      (e34 ▸ mapped_read he (hn.1.reads he) w1) (e34 ▸ w2) (fun q hq ↦ by cases hq)
      ⟨s, 0, hn, rfl, by omega, rfl, ?_, e35⟩) μ_bytes
    exact (BitVec.add_zero _).symm
  · -- one byte
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hsome hc.2.2.1)
    obtain ⟨p, l1, l2, hlt, h3, h4, h5⟩ := hname s hs
    have h1 : s.utf8ByteSize = 1 := by
      have := hone.symm.trans hc.1
      rw [Bool.not_eq_false', decide_eq_true_eq, l2] at this
      have := congrArg BitVec.toNat this
      rwa [toNat_of_ofNat rfl hlt] at this
    have hn := hph' (σ := σHashOne) (by decide) rfl rfl hm (edgeOk2_within ok_hint.2.2) s hs
    have hpc : st'.pc = Host.addrOf (k + hashOdd.i) := hpc
    have e34 : gOf σHashOne (hint.envAt k g st.data) 34 = p := l1
    obtain ⟨w1, w2⟩ := hwin (n := 1) h3 h5 (by omega)
    refine Goal.to (j' := 6) (step1 (B := hashOdd) (P' := fact c cur 6) he rfl (by decide) rfl (al := []) rfl hA hm hpc ok_hint.2.2
      hn.1.base.bg hn.1.held.own (by decide) (e34 ▸ win_read he w1 w2 (by decide) (by decide) (by decide))
      (e34 ▸ mapped_read he (hn.1.reads he) w1) (e34 ▸ w2) (fun q hq ↦ by cases hq)
      ⟨s, hn, by rw [h1], by rw [h1]; rfl, ?_⟩) μ_one
    rw [h1]
    exact (BitVec.add_zero _).symm

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
