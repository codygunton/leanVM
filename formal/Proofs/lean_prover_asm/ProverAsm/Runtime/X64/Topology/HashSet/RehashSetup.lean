module

public import ProverAsm.Runtime.X64.Topology.HashSet.RehashCopy
public import ProverAsm.Runtime.X64.CallRule
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.HashSet.RehashWalks
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `reserve_rehash`: its start

The new size (`at0`, `at33`), the block's size and `malloc` (`at77`), `memset` of the control bytes (`at102`) and the
loop's first group (`at119`, `at124`). `walkF` is a walk that spills words in the frame; `Base.call` a call that takes
no block. The table is full, so the rehash in place (`42`) is not reached.
-/

namespace ProverAsm.Runtime.Topo.HashSet.Rehash

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.HashTable
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt scratch_iff scratchRet_iff stackOk_mapped not_isNone_of_isSome)
open ProverX64V3Clmul.Shim.Drop.Hints (nlo not32_lo)
open ProverX64V3Clmul.Std.MakeHasherClosure0 (code jumpTargets)

@[expose] public section

/-- The spilled words of the start: the old table's mask and count. -/
def exA (t : SetTab) : List (Nat × BitVec 64) := [(16, BitVec.ofNat 64 t.mask), (32, BitVec.ofNat 64 t.items)]

/-- A walk's writes `lim`, all in the frame, miss the kept words. -/
def missOk (lim : List (Nat × Nat × Nat)) (ex : List (Nat × BitVec 64)) : Bool :=
  lim.all fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 80) &&
    ex.all fun e ↦ decide (e.1 + 8 ≤ 80) && (decide (q.2.2 ≤ e.1) || decide (e.1 + 8 ≤ q.2.1))

/-! ## The new size's terms -/

/-- `bucket_mask_to_capacity(m)`, for 8 buckets or more. -/
def capR (m : Sym) : Sym :=
  .bin .sub .W64 (.bin .and .W64 (.bin .add .W64 m (.lit 1)) (.lit 18446744073709551608))
    (.bin .shr .W64 (.bin .add .W64 m (.lit 1)) (.lit 3))

/-- The old capacity. -/
def capM (m : Sym) : Sym := .ite (.cmp .ult .W64 m (.lit 8)) m (capR m)

/-- The old capacity and one. -/
def cap1 (m : Sym) : Sym :=
  .ite (.cmp .ult .W64 m (.lit 8)) (.bin .add .W64 m (.lit 1)) (.bin .add .W64 (capR m) (.lit 1))

/-- The entries the new table is for: the greater of one more than the old one holds and than its capacity. -/
def sizeM (i m : Sym) : Sym :=
  .ite (.or (.cmp .ult .W64 (cap1 m) (.bin .add .W64 i (.lit 1))) (.cmp .eq .W64 (cap1 m) (.bin .add .W64 i (.lit 1))))
    (.bin .add .W64 i (.lit 1)) (cap1 m)

/-- The registers after the new table's allocation. -/
structure New (m0 m : MachineData) (nb : BitVec 64) (b : Nat) : Prop where
  r12 : reg m .r12 = nb + BitVec.ofNat 64 (24 * b)
  r14 : reg m .r14 = BitVec.ofNat 64 (capOf (b - 1))
  r15 : reg m .r15 = reg m0 .rdi

end

public section

section
variable [Kraken.Labels] {env : Env} {m i : Sym} {n : Nat}

theorem inc_val {x : Sym} (hx : (x.eval env).toNat = n) (hn : n < 2 ^ 63) :
    ((Sym.bin .add .W64 x (.lit 1)).eval env).toNat = n + 1 := by
  rw [add64, BitVec.toNat_add, hx, show ((Sym.lit 1).eval env).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

theorem capR_val (hm : (m.eval env).toNat = n) (hn : n < 2 ^ 59) :
    ((capR m).eval env).toNat = (n + 1) / 8 * 7 := by
  have h1 := inc_val hm (Nat.lt_trans hn (by decide))
  have h2 : ((Sym.bin .and .W64 (.bin .add .W64 m (.lit 1)) (.lit 18446744073709551608)).eval env).toNat =
      (n + 1) / 8 * 8 := by
    rw [and_eval]
    exact (and_high (c := 3) (by decide) _).trans (by rw [h1])
  have h3 : ((Sym.bin .shr .W64 (.bin .add .W64 m (.lit 1)) (.lit 3)).eval env).toNat = (n + 1) / 8 := by
    refine (ProverAsm.Commit.X64.shr_toNat _ (show (BitVec.ofNat 64 3).toNat < 64 by decide)).trans ?_
    rw [h1]
    exact Nat.shiftRight_eq_div_pow _ _
  rw [capR, sub64, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h2, h3]; omega), h2, h3]
  omega

theorem lt8 (hm : (m.eval env).toNat = n) :
    (SBool.cmp .ult .W64 m (.lit 8)).eval env = decide (n < 8) := by
  rw [ult64, hm]
  rfl

/-- **The old capacity.** -/
theorem capM_val (hm : (m.eval env).toNat = n) (hn : n < 2 ^ 59) : ((capM m).eval env).toNat = capOf n := by
  unfold capM capOf
  by_cases h : n < 8
  · rw [ite_true ((lt8 hm).trans (decide_eq_true h)), hm, ite_eq_left h]
  · rw [ite_false ((lt8 hm).trans (decide_eq_false h)), capR_val hm hn, ite_eq_right h]

theorem cap1_val (hm : (m.eval env).toNat = n) (hn : n < 2 ^ 59) : ((cap1 m).eval env).toNat = capOf n + 1 := by
  unfold cap1 capOf
  by_cases h : n < 8
  · rw [ite_true ((lt8 hm).trans (decide_eq_true h)), inc_val hm (by omega), ite_eq_left h]
  · rw [ite_false ((lt8 hm).trans (decide_eq_false h)), inc_val (capR_val hm hn) (by omega), ite_eq_right h]

/-- **The new size** of a full table: one more entry than it holds. -/
theorem sizeM_val (hm : (m.eval env).toNat = n) (hn : n < 2 ^ 59) (hi : (i.eval env).toNat = capOf n) :
    ((sizeM i m).eval env).toNat = capOf n + 1 := by
  have hc := RawTable.capOf_lt n
  unfold sizeM
  cases h : (SBool.or (.cmp .ult .W64 (cap1 m) (.bin .add .W64 i (.lit 1)))
    (.cmp .eq .W64 (cap1 m) (.bin .add .W64 i (.lit 1)))).eval env
  · rw [ite_false h, cap1_val hm hn]
  · rw [ite_true h, inc_val hi (by omega)]

/-- **A full table is not rehashed in place.** -/
theorem not_in_place (hm : (m.eval env).toNat = n) (hn : n < 2 ^ 59) (hi : (i.eval env).toNat = capOf n) :
    (SBool.or (.cmp .ult .W64 (.bin .add .W64 i (.lit 1)) (.bin .shr .W64 (capM m) (.lit 1)))
      (.cmp .eq .W64 (.bin .add .W64 i (.lit 1)) (.bin .shr .W64 (capM m) (.lit 1)))).eval env = false := by
  have hc := RawTable.capOf_lt n
  have h1 := inc_val hi (by omega)
  have h2 : ((Sym.bin .shr .W64 (capM m) (.lit 1)).eval env).toNat = capOf n / 2 := by
    refine (ProverAsm.Commit.X64.shr_toNat _ (show (BitVec.ofNat 64 1).toNat < 64 by decide)).trans ?_
    rw [capM_val hm hn]
    exact Nat.shiftRight_eq_div_pow _ 1
  rw [SBool.eval, ult64, eq64, h1, h2, decide_eq_false (by omega), decide_eq_false fun h ↦ by
    have := congrArg BitVec.toNat h
    rw [h1, h2] at this
    omega]
  rfl

end

/-! ## Walks and calls -/

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ0 σ σ' : RtState} {ctrl : BitVec 64} {t : SetTab}
  {m0 m m1 m2 : MachineData} {R L : List Blk} {ex : List (Nat × BitVec 64)} {d : Nat}

/-- One more spilled word. -/
theorem Base.add (h : Base rt S σ0 R ctrl t m0 σ L ex d m) {o : Nat} {x : BitVec 64}
    (hw : WordAt m.dmem (HashSet.fr 128 m0 + BitVec.ofNat 64 o) 8 x.toNat) :
    Base rt S σ0 R ctrl t m0 σ L ((o, x) :: ex) d m := ⟨h.body, h.fr.add hw, h.old⟩

/-- **A call that takes no block and writes its own stack.** -/
theorem Base.call {gv : List Blk} (he : Ent rt S σ0 ctrl t m0) (h : Base rt S σ0 R ctrl t m0 σ L ex 0 m1)
    (hS : 128 + S' ≤ S) (hex : aboveOk 8 128 ex pu = true) (e : Eff rt S' σ σ' NoG [] gv m1 m2)
    (hr : rspOf m2 = rspOf m1 + 8#64) (hL : ∀ p, InBlks (setBlk ctrl t) p → InBlks L p) :
    Base rt S σ0 R ctrl t m0 σ' (gv ++ L) ex 8 m2 := by
  obtain ⟨hB2, hf2⟩ := eff_next (b := 8) h.body h.fr he.pre he.ok.2.2 hS (fun _ h ↦ .inl h) (Nat.le_refl _) hex rfl e
    hr (L' := L) (.refl _) (fun _ h ↦ h.elim) fun _ _ _ h ↦ h
  refine ⟨hB2, hf2, fun p hp ↦ Eq.trans ?_ (h.old p hp)⟩
  rcases hp with hp | hp
  · obtain ⟨j, hj, rfl⟩ := inRange_off hp
    exact hdr_through he h.body h.fr.rsp0 hS e (fun _ h ↦ absurd h not_inBlks_nil) id hj
  · exact blk_through he h.body h.fr.rsp0 hS e (hL p hp) not_inBlks_nil id

end

section
variable [Host] {rt : Runtime} {S S0 k : Nat} {σ0 σ : RtState} {ctrl : BitVec 64} {t : SetTab} {m0 : MachineData}
  {R L : List Blk} {ex : List (Nat × BitVec 64)} {nb : BitVec 64} {b : Nat} {st : MachineState}

/-- **A walk that writes in the frame only**, not the kept words; `Ws` are ranges it might write. -/
theorem walkF (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 ctrl t m0) (hS : 128 ≤ S)
    (h : Base rt S σ0 R ctrl t m0 σ L ex 8 st.data) (lim : List (Nat × Nat × Nat)) (hmiss : missOk lim ex = true)
    {Ws Rs : List Blk} (hWs : ∀ r ∈ Ws ++ Rs, Win S m0 st.data r)
    (hpw : Ws.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hap : ∀ w ∈ Ws, ∀ r ∈ Rs, Apart w.1 w.2 r.1 r.2)
    {ws rs : List Nat} (hws : ws = Ws.map (·.2)) (hrs : rs = Rs.map (·.2)) {i j : Nat} {regs : List (Reg64 × Sym)}
    {labs : List (Label × Nat)} {kn : List Write} {al : List (Sym × Nat × Int)} {bd : List (Sym × Nat)}
    {lv : List Leaf} (hw : run code jumpTargets cuts i (cutS ws rs regs labs kn al bd) = some lv)
    (hpc : st.pc = Host.addrOf (k + i)) (hj : retsTo j lv = true)
    (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 =
      p.2.eval (wenv 128 m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)) regs)
    (hl : AllOf (fun p ↦ (wenv 128 m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec).base p.2 =
      (Kraken.Labels.label! p.1).toBitVec) labs)
    (hk : ∀ w ∈ kn, ∀ i < w.n, st.data.dmem.get? ((wenv 128 m0 Ws Rs st.data
      (Host.addrOf (k + j)).toBitVec).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (wenv 128 m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)) i))
    (ha : AllOf (fun p ↦ p.1.eval (wenv 128 m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) =
      (wenv 128 m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hb : AllOf (fun p ↦ (p.1.eval (wenv 128 m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)).toNat < p.2) bd)
    (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true) {P : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st1, lf.Holds (wenv 128 m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) k st1 →
      (∀ d : Nat, lf.S.reg .rsp = some (.ptr 0 (d : Int)) → Base rt S σ0 R ctrl t m0 σ L ex d st1.data) →
      (∀ p, ¬ scratchRet m0 S p → st1.data.dmem.get? p = st.data.dmem.get? p) → Eventually (step1 Host.exe) P st1) :
    Eventually (step1 Host.exe) P st := by
  subst hws hrs
  have hsz : ∀ rs : List Blk, RegionsOk (rs.map (·.2)) rs := fun rs ↦ by
    induction rs with
    | nil => trivial
    | cons r rs ih => exact ⟨rfl, ih⟩
  refine wstep (Ws := Ws) (Rs := Rs) hp hw (wenv_wf he.pre.1 hS (h.body.stack he.pre he.ok.2.2) hWs hpw hap) hpc hj
    (by rw [List.length_map, List.length_map]) ⟨rfl, by rw [← List.map_append]; exact hsz _⟩ ⟨h.fr.rsp, hr⟩ hl hk ha hb
    lim hlim fun lf hlf st1 hh hk1 hs ↦ ?_
  have h2 := he.pre.1.1
  have h3 := he.pre.1.2.1
  have h4 := fr_toNat he.pre.1 hS
  -- A written byte is in the frame, below its pushed registers and off its kept words.
  have hin : ∀ p, InLim (wenv 128 m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) lim p → ∃ q ∈ lim, q.2.2 ≤ 80 ∧
      (∀ e ∈ ex, q.2.2 ≤ e.1 ∨ e.1 + 8 ≤ q.2.1) ∧ (rspOf m0).toNat - 128 + q.2.1 ≤ p.toNat ∧
      p.toNat < (rspOf m0).toNat - 128 + q.2.2 := fun p ⟨q, hq, x, sz, hx, h5, h6⟩ ↦ by
    have h7 := List.all_eq_true.mp hmiss q hq
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h7
    rw [h7.1.1] at hx
    have hx' : some (fr 128 m0, 128 + 8) = some (x, sz) := hx
    cases hx'
    rw [h4] at h5 h6
    exact ⟨q, hq, h7.1.2, fun e he' ↦ (h7.2 e he').2, h5, h6⟩
  have hoff : ∀ p, ¬ scratchRet m0 S p → st1.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦ hs p fun hi ↦ by
    obtain ⟨q, -, h5, -, h6, h7⟩ := hin p hi
    refine hp ?_
    rw [scratchRet_iff h2 h3]
    omega
  refine cont lf hlf st1 hh (fun d hd ↦ h.keep he ?_ ⟨?_, fun q hq ↦ ?_, (fun _ h ↦ nomatch h), hh.1.df.trans h.fr.df⟩
    hoff) hoff
  · refine h.body.write he.wr hk1 hs fun p hp ↦ .inl (.inl ?_)
    obtain ⟨q, -, h5, -, h6, h7⟩ := hin p hp
    rw [scratch_iff h2]
    omega
  · exact (hh.1.regs .rsp _ hd).trans (eval_ptr (sz := 128 + 8) rfl d)
  · refine (h.fr.saved q hq).of_agree fun i hi ↦ hs _ fun hp ↦ ?_
    rw [addr_add] at hp
    obtain ⟨q', hq', h5, h6, h7, h8⟩ := hin _ hp
    rcases List.mem_append.mp hq with hq | hq
    · have h9 := List.all_eq_true.mp hmiss q' hq'
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h9
      have h10 := (h9.2 q hq).1
      rw [fr_off he.pre.1 hS (by omega)] at h7 h8
      have := h6 q hq
      omega
    · -- A pushed register or the return address.
      have h9 : 80 ≤ q.1 ∧ q.1 ≤ 128 := by
        simp only [svOf, pu, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> simp
      rw [fr_off he.pre.1 hS (by omega)] at h7 h8
      omega

/-! ## The loop's start -/

/-- **The first group of the old table.** -/
theorem at124 (hp : NativeRustcX64.Placed code k) (hh1 : HashOneSpec S0) (he : Ent rt S σ0 ctrl t m0) (hS : 128 + S0 ≤ S)
    (fin : ∀ st σ u l, Done rt S σ0 R ctrl t m0 σ nb b u l st.data → st.pc = Host.addrOf (k + 386) →
      Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st)
    (h : Mid rt S σ0 R ctrl t m0 σ nb b [(24, reg m0 .rdi), (64, BitVec.ofNat 64 (capOf (b - 1))),
      (40, BitVec.ofNat 64 (b - 1)), (16, BitVec.ofNat 64 t.mask), (32, BitVec.ofNat 64 t.items)] 8 (fresh (b - 1)) []
      st.data) (hroom : Room t nb b) (hn : New m0 st.data nb b) (hax : reg st.data .rax = BitVec.ofNat 64 t.items)
    (hi : t.items ≠ 0) (hpc : st.pc = Host.addrOf (k + 124)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st := by
  have hS' : 128 ≤ S := by omega
  have hm0 : t.mask ≠ 0 := fun h0 ↦ hi (by rw [he.items_eq, h0]; rfl)
  have hold := h.base.oldMem he hm0
  have hhdr := hdr_win he h.base.body
  have hw := blk_win (o := 24 * (t.mask + 1) + 0) (k := 16) he h.base (old_mem he hm0) (by decide) (by omega)
  have ec : oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + 0) = ctrl := by
    rw [ctrl_at]
    exact BitVec.add_zero _
  rw [ec] at hw
  -- The header is apart from the old block.
  have hsub : ∀ p, InRange ctrl 16 p → InBlks (setBlk ctrl t) p := fun p hp ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_off hp
    have hl := h.base.body.at_.2.1.2.2 _ (h.base.body.mem_live (old_mem (nb := nb) (b := b) he hm0))
    rw [he.blk hm0, ← ctrl_at (ctrl := ctrl) (t := t)]
    exact inBlks_single.mpr (inRange_at hl.2.1
      (show 24 * (t.mask + 1) + j < 25 * (t.mask + 1) + 16 by omega))
  have hap : Apart (reg m0 .rdi) 32 ctrl 16 := apart_of_off (by decide) (by decide) he.out.1.2.1 hw.2.2.1
    fun j hj hq ↦ he.off j hj (hsub _ hq)
  have hld : (Sym.load 1 0 8).eval (wenv 128 m0 [(reg m0 .rdi, 32)] [(ctrl, 16)] st.data
      (Host.addrOf (k + 0)).toBitVec) = ctrl := by
    have hw0 : WordAt st.data.dmem (reg m0 .rdi) 8 ctrl.toNat := he.set.ptr.of_agree fun j hj ↦
      h.base.old _ (.inl (inRange_at he.out.1.2.1 (by omega)))
    exact (load_word (BitVec.add_zero _) hw0).trans (ofNat_self _)
  refine walkF hp he hS' h.base [(0, 72, 80)] rfl (Ws := [(reg m0 .rdi, 32)]) (Rs := [(ctrl, 16)]) (fun r hr ↦ ?_)
    (List.pairwise_singleton _ _) (fun w hw' r hr ↦ ?_) rfl rfl (j := 0) w124 hpc (by decide +kernel)
    ⟨hn.r15.trans (BitVec.add_zero _).symm, trivial⟩ trivial (fun _ h ↦ nomatch h) ⟨al0 rfl hld, trivial⟩
    ⟨al16_ok rfl (he.set.tab hm0).align, trivial⟩ (by decide +kernel) fun lf hlf st1 hh hB1 hoff ↦ ?_
  · rcases List.mem_append.mp hr with hr | hr <;> rw [List.mem_singleton] at hr <;> subst hr
    · exact hhdr
    · exact hw
  · rw [List.mem_singleton] at hw' hr
    subst hw' hr
    exact hap
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc1⟩ := hh
  have hb1 := hB1 8 rfl
  have w72 := word_written hm (r := 0) (o := 72) (n := 8) (b := fr 128 m0) (sz := 128 + 8) rfl (by decide)
    (v := .load 1 0 8) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rw [hld] at w72
  have hmid : Mid rt S σ0 R ctrl t m0 σ nb b (exD ctrl t m0 b) 8 (fresh (b - 1)) [] st1.data :=
    h.keep he (hb1.add w72) hoff
  -- The group's full bytes.
  have hgrp : GrpAt (wenv 128 m0 [(reg m0 .rdi, 32)] [(ctrl, 16)] st.data (Host.addrOf (k + 0)).toBitVec) 2
      (fun j ↦ t.ctrl (16 * 0 + j)) := fun j hj ↦ by
    show _ = some (t.ctrl (16 * 0 + j))
    rw [Env.base_eq (n := 16) rfl, Nat.mul_zero, Nat.zero_add]
    have := hold.ctrlB j (by omega)
    rwa [ctrl_at] at this
  have hful := nlo_fulls (x := reg st1.data .r14) hgrp (by
    rw [show reg st1.data .r14 = UnOp.apply .not .W32 ((msk 2).eval (wenv 128 m0 [(reg m0 .rdi, 32)] [(ctrl, 16)]
      st.data (Host.addrOf (k + 0)).toBitVec)) from hm.regs .r14 (.un .not .W32 (msk 2)) (by decide +kernel)]
    exact not32_lo _)
  have hlen : (rest t 0).length = t.items := by
    rw [rest_zero, he.tab.items]
    rfl
  refine loop hp hh1 he hS fin (rest t 0).length (G := 0) (n := 0) (c := 0) ⟨hmid, hroom, Nat.zero_le _, fun h0 ↦ hi
    (by rw [← hlen, h0]; rfl), ?_, (hm.regs .r12 _ rfl).trans hn.r12, hm.regs .rbx _ rfl, ?_, ?_,
    (hm.regs .rdi _ rfl).trans hld⟩ (Nat.le_refl _) rfl (by decide) hful hpc1
  · rw [rest_zero]
    exact .refl _
  · exact ((hm.regs .rbp _ rfl).trans hld).trans (BitVec.add_zero _).symm
  · rw [hlen]
    exact (hm.regs .r15 _ rfl).trans hax

/-- **The new table is empty.** Has the old one a string. -/
theorem at119 (hp : NativeRustcX64.Placed code k) (hh1 : HashOneSpec S0) (he : Ent rt S σ0 ctrl t m0) (hS : 128 + S0 ≤ S)
    (fin : ∀ st σ u l, Done rt S σ0 R ctrl t m0 σ nb b u l st.data → st.pc = Host.addrOf (k + 386) →
      Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st)
    (h : Mid rt S σ0 R ctrl t m0 σ nb b ((40, BitVec.ofNat 64 (b - 1)) :: exA t) 8 (fresh (b - 1)) [] st.data)
    (hroom : Room t nb b) (hn : New m0 st.data nb b) (hpc : st.pc = Host.addrOf (k + 119)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st := by
  have hS' : 128 ≤ S := by omega
  have hmask := he.mask_lt
  have hitems := he.items_eq
  have hcl := RawTable.capOf_lt t.mask
  have hitn : (BitVec.ofNat 64 t.items).toNat = t.items := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ld : ∀ {o : Nat} {y : BitVec 64}, (o, y) ∈ (40, BitVec.ofNat 64 (b - 1)) :: exA t →
      (Sym.load 0 o 8).eval (wenv 128 m0 [(reg m0 .rdi, 32)] [] st.data (Host.addrOf (k + 0)).toBitVec) = y :=
    fun hy ↦ h.base.fr.load (List.mem_append_left _ hy)
  have ld32 := ld (o := 32) (y := BitVec.ofNat 64 t.items) (by simp [exA])
  refine walkF hp he hS' h.base [(0, 24, 32), (0, 64, 72)] rfl (Ws := [(reg m0 .rdi, 32)]) (Rs := []) (fun r hr ↦ ?_)
    (List.pairwise_singleton _ _) (fun _ _ _ h ↦ nomatch h) rfl rfl (j := 0) w119 hpc (by decide +kernel)
    ⟨hn.r15.trans (BitVec.add_zero _).symm, trivial⟩ trivial (fun _ h ↦ nomatch h) trivial trivial (by decide +kernel)
    fun lf hlf st1 hh hB1 hoff ↦ ?_
  · rcases List.mem_append.mp hr with hr | hr
    · rw [List.mem_singleton] at hr
      subst hr
      exact hdr_win he h.base.body
    · exact nomatch hr
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- No string.
    obtain ⟨hm, hc, hpc1⟩ := hh
    have hz : t.items = 0 := by
      have h1 : (Sym.load 0 32 8).eval (wenv 128 m0 [(reg m0 .rdi, 32)] [] st.data (Host.addrOf (k + 0)).toBitVec) =
        0 := zero64 hc.1
      rw [ld32] at h1
      rw [← hitn, h1]
      rfl
    have hw0 : WordAt st.data.dmem (reg m0 .rdi) 8 ctrl.toNat := he.set.ptr.of_agree fun j hj ↦
      h.base.old _ (.inl (inRange_at he.out.1.2.1 (by omega)))
    have hb1 := hB1 8 rfl
    refine fin st1 σ _ _ ⟨h.keep he ⟨hb1.body, hb1.fr.sub (fun _ h ↦ nomatch h), hb1.old⟩ hoff, hroom, ?_,
      (hm.regs .r12 _ rfl).trans hn.r12, (hm.regs .r8 _ rfl).trans (ld (by simp)),
      (hm.regs .r9 _ rfl).trans (ld (by simp [exA])),
      (hm.regs .rdi _ rfl).trans ((load_word (BitVec.add_zero _) hw0).trans (ofNat_self _)),
      (hm.regs .r14 _ rfl).trans hn.r14, (hm.regs .rax _ rfl).trans (ld (by simp [exA])),
      (hm.regs .r15 _ rfl).trans (BitVec.add_zero _)⟩ hpc1
    have : (setStrs t).length = 0 := by rw [← count_none_length, ← he.tab.items, hz]
    rw [List.length_eq_zero_iff.mp this]
  · rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm, hc, hpc1⟩ := hh
    have hlt : ∀ y : BitVec 64, y.toNat < 256 ^ 8 := fun y ↦ Nat.lt_of_lt_of_eq y.isLt (by decide)
    have w24 := word_written hm (r := 0) (o := 24) (n := 8) (b := fr 128 m0) (sz := 128 + 8) rfl (by decide)
      (v := .ptr 1 0) (by decide +kernel) (hlt _)
    have w64 := word_written hm (r := 0) (o := 64) (n := 8) (b := fr 128 m0) (sz := 128 + 8) rfl (by decide)
      (v := .reg .r14) (by decide +kernel) (hlt _)
    rw [show (Sym.ptr 1 0).eval (wenv 128 m0 [(reg m0 .rdi, 32)] [] st.data (Host.addrOf (k + 0)).toBitVec) =
      reg m0 .rdi from BitVec.add_zero _] at w24
    rw [show (Sym.reg .r14).eval (wenv 128 m0 [(reg m0 .rdi, 32)] [] st.data (Host.addrOf (k + 0)).toBitVec) = _ from
      hn.r14] at w64
    refine at124 hp hh1 he hS fin (h.keep he (((hB1 8 rfl).add w64).add w24) hoff) hroom
      ⟨(hm.regs .r12 _ rfl).trans hn.r12, (hm.regs .r14 _ rfl).trans hn.r14,
        (hm.regs .r15 _ rfl).trans (BitVec.add_zero _)⟩
      ((hm.regs .rax _ rfl).trans (ld (by simp [exA]))) (fun hz ↦ ?_) hpc1
    have h1 : (Sym.load 0 32 8).eval (wenv 128 m0 [(reg m0 .rdi, 32)] [] st.data (Host.addrOf (k + 0)).toBitVec) ≠ 0 :=
      ne64 hc.1
    rw [ld32, hz] at h1
    exact h1 rfl

/-! ## The allocation -/

omit [Host] in
/-- `memset`: the callee-saved registers, and memory but for the call's stack and the destination, which it fills. -/
theorem memset_same {S : Nat} {m m' : MachineData} (h : UpToScratch S MemsetPost m m') :
    Saved m m' ∧ (SameOutside m.dmem m'.dmem fun p ↦ scratch m S p ∨ InRange (reg m .rdi) (reg m .rdx).toNat p) ∧
      ∀ i < (reg m .rdx).toNat, ¬ scratch m S (reg m .rdi + BitVec.ofNat 64 i) →
        m'.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) = some (UInt8.ofNat (reg m .rsi).toNat) := by
  obtain ⟨⟨d, hq, hs⟩, hk⟩ := h
  refine ⟨⟨hq.2.2.2.1, hk⟩, fun p hp ↦ (hs p fun h ↦ hp (.inl h)).trans (hq.2.2.1 p fun h ↦ hp (.inr h)),
    fun i hi hns ↦ (hs _ hns).trans ?_⟩
  have := hq.2.1 i (by rw [List.length_replicate]; exact hi)
  rwa [List.getElem_replicate] at this

/-- **From `malloc`'s return**: a failed allocation is a stop; else the control bytes are set to `EMPTY`. -/
theorem at102 (hp : NativeRustcX64.Placed code k) (hset : MemsetSpec rt S0) (hh1 : HashOneSpec S0) (he : Ent rt S σ0 ctrl t m0)
    (hS : 128 + S0 ≤ S) (hb : BOk (t.items + 1) (reg st.data .r13)) (hbn : (reg st.data .r13).toNat = b)
    (hble : b ≤ 2 ^ 59)
    (fin : ∀ st σ u l, Done rt S σ0 R ctrl t m0 σ (nb := nb) (b := b) u l st.data → st.pc = Host.addrOf (k + 386) →
      Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st) (hnb : reg st.data .rax = nb)
    (h : Base rt S σ0 R ctrl t m0 σ ((if nb = 0 then [] else [tabBlk nb b]) ++ setBlk ctrl t) (exA t) 8 st.data)
    (hal : nb ≠ 0 → nb.toNat % 16 = 0) (hbx : (reg st.data .rbx).toNat = b + 16)
    (hbp : reg st.data .rbp = BitVec.ofNat 64 (24 * b)) (h15 : reg st.data .r15 = reg m0 .rdi)
    (hpc : st.pc = Host.addrOf (k + 102)) : Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st := by
  have hS' : 128 ≤ S := by omega
  have hsym : "memset" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hpow, -, hcapb⟩ := hb
  rw [hbn] at hpow hcapb
  have hpow' : Pow b := hpow
  obtain ⟨q, hq, hq0⟩ := hpow'.four
  refine walkF hp he hS' h [(0, 0, 8), (0, 40, 48)] rfl (Ws := []) (Rs := [(gotAddr "memset", 8)]) (fun r hr ↦ ?_)
    .nil (fun _ h ↦ nomatch h) rfl rfl (j := 119) w102 hpc (by decide +kernel) trivial ⟨rfl, trivial⟩ (fun w hw ↦ ?_)
    trivial trivial (by decide +kernel) fun lf hlf st1 hh hB1 hoff ↦ ?_
  · rw [List.nil_append, List.mem_singleton] at hr
    subst hr
    exact slot_win he.pre h.body.at_ hsym
  · rw [List.mem_singleton] at hw
    subst hw
    exact slot_known h.body.at_ hsym
  rcases List.mem_cons.mp hlf with rfl | hlf
  · exact at402 hp he hS' (hB1 8 rfl) rfl hh.2.2
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, hc, hpc1⟩ := hh
  have hne : nb ≠ 0 := hnb ▸ ne64 hc.1
  rw [ite_eq_right hne, List.singleton_append] at h hB1
  have hb1 := hB1 0 rfl
  have hl := hb1.body.at_.2.1.2.2 _ (hb1.body.mem_live List.mem_cons_self)
  -- The arguments.
  have hdi : reg st1.data .rdi = nb + BitVec.ofNat 64 (24 * b) := by
    refine (hm.regs .rdi _ rfl).trans (add64.trans ?_)
    show reg st.data .rbp + reg st.data .rax = _
    rw [hbp, hnb, BitVec.add_comm]
  have h12 : reg st1.data .r12 = nb + BitVec.ofNat 64 (24 * b) :=
    ((hm.regs .r12 _ rfl).trans (hm.regs .rdi _ rfl).symm).trans hdi
  have hdx : (reg st1.data .rdx).toNat = b + 16 := (congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans hbx
  have hsi : (reg st1.data .rsi).toNat = 255 := congrArg BitVec.toNat (hm.regs .rsi _ rfl)
  obtain ⟨hcb, hmb⟩ := capB_eq (add := t.items + 1) ⟨by rw [hbn]; exact hpow,
    by rw [hbn]; exact Nat.le_trans hble (by decide), by rw [hbn]; exact hcapb⟩
  rw [hbn] at hcb hmb
  have h14 : reg st1.data .r14 = BitVec.ofNat 64 (capOf (b - 1)) := by
    rw [← hcb, ofNat_self]
    exact hm.regs .r14 (capS (.reg .r13)) (by decide +kernel)
  have w40 := word_written hm (r := 0) (o := 40) (n := 8) (b := fr 128 m0) (sz := 128 + 8) rfl (by decide)
    (v := .bin .add .W64 (.reg .r13) (.lit 18446744073709551615)) (by decide +kernel)
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rw [show ((Sym.bin .add .W64 (.reg .r13) (.lit 18446744073709551615)).eval (wenv 128 m0 []
    [(gotAddr "memset", 8)] st.data (Host.addrOf (k + 119)).toBitVec)) = BitVec.ofNat 64 (b - 1) from by
      rw [← hmb, ofNat_self]
      rfl] at w40
  have hb2 := hb1.add w40
  -- The destination.
  have hwin := blk_win (o := 24 * b) (k := b + 16) he hb1 List.mem_cons_self (by omega) (by omega)
  have hoffw : ∀ i < b + 16, ¬ scratchRet m0 S (nb + BitVec.ofNat 64 (24 * b) + BitVec.ofNat 64 i) := hwin.2.2.2
  have hr1 := hb1.fr.rsp0
  have hst := stackOk_down he.pre.1 (hb1.body.stack he.pre he.ok.2.2) hr1 hS
  have h0 := he.pre.1.1
  have h0' := he.pre.1.2.1
  have hf := fr_toNat he.pre.1 hS'
  have hns : ∀ i < b + 16, ¬ scratch st1.data S0 (nb + BitVec.ofNat 64 (24 * b) + BitVec.ofNat 64 i) := fun i hi hq ↦ by
    refine hoffw i hi ?_
    rw [scratch_iff hst.1, hr1, hf] at hq
    rw [scratchRet_iff h0 h0']
    omega
  refine Eventually.bind (Spec.apply hset hpc1.1 ⟨?_, hst, .of_rt (by call_rule hb1.fr.df) (hb1.body.rtPre he.pre he.ok.2.2 hb1.fr.rsp0 hS) fun q hq ↦ ?_⟩) fun st2 ⟨h1, h2, h3, h4⟩ ↦ ?_
  rotate_left
  · rw [hdi, hdx] at hq
    have ho := hb1.body.at_.2.1.1 _ (hb1.body.mem_live List.mem_cons_self) (24 * b + (q - (nb + BitVec.ofNat 64 (24 * b))).toNat) (by
      have : (q - (nb + BitVec.ofNat 64 (24 * b))).toNat < b + 16 := hq
      show _ < 25 * b + 16; omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at ho
  rotate_left
  · unfold MemsetPre
    simp only [hdi, hdx]
    refine ⟨StackOk.mono hst (Nat.zero_le _), hwin.2.1, hwin.2.2.1, apart_of_off (by omega) (by decide) hwin.2.2.1 ?_
      fun i hi hq ↦ hoffw i hi ?_⟩
    · unfold NoWrap
      rw [hr1, hf]
      omega
    · rw [hr1, Sym.inRange_iff (by rw [hf]; omega), hf] at hq
      rw [scratchRet_iff h0 h0']
      omega
  obtain ⟨hsv, hsm, hfill⟩ := memset_same h3
  simp only [hdi, hdx, hsi] at hsm hfill
  -- The state after it.
  have hV : ∀ p, scratch st1.data S0 p ∨ InRange (nb + BitVec.ofNat 64 (24 * b)) (b + 16) p →
      scratch m0 S p ∨ InBlks [tabBlk nb b] p := fun p hp ↦ hp.imp (fun hp ↦ by
    rw [scratch_iff hst.1, hr1, hf] at hp
    rw [scratch_iff h0]
    omega) fun hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hp
    rw [addr_add]
    exact inBlks_single.mpr (inRange_at hl.2.1 (show 24 * b + i < 25 * b + 16 by omega))
  have hB2 : Body rt σ0 (setBlk ctrl t) (Wr S m0) R m0 σ (tabBlk nb b :: setBlk ctrl t) st2.data :=
    hb1.body.write he.wr hsv.2 hsm fun p hp ↦ (hV p hp).imp .inl fun ⟨x, hx, h⟩ ↦ ⟨x, by
      rw [List.mem_singleton] at hx
      rw [hx]
      exact List.mem_cons_self, h⟩
  have hf2 : Fr 128 8 ((40, BitVec.ofNat 64 (b - 1)) :: exA t) pu [] m0 st2.data := by
    refine hb2.fr.call (b := 16) hsv.1 h2 h4 hsm rfl (fun o h5 h6 hp ↦ ?_) rfl
    have hsc := frame_scr he.pre.1 hS' h6
    rcases hp with hp | hp
    · rw [scratch_iff hst.1, hr1, hf, fr_off he.pre.1 hS' h6] at hp
      omega
    · obtain ⟨i, hi, he'⟩ := inRange_off hp
      exact hoffw i hi (he' ▸ hsc)
  have hthru : ∀ p, InRange (reg m0 .rdi) 32 p ∨ InBlks (setBlk ctrl t) p →
      st2.data.dmem.get? p = st1.data.dmem.get? p := fun p hp ↦ hsm p fun hq ↦ by
    rcases hV p hq with hq | hq
    · refine hb1.safe he (hp.imp id .inl) ?_
      rw [scratch_iff h0] at hq
      rw [scratchRet_iff h0 h0']
      omega
    · have hz := hb1.body.zone p (by
        obtain ⟨x, hx, h⟩ := hq
        rw [List.mem_singleton] at hx
        exact ⟨x, by rw [hx]; exact List.mem_cons_self, h⟩)
      rcases hp with hp | ⟨x, hx, hp⟩
      · obtain ⟨i, hi, rfl⟩ := inRange_off hp
        exact not_zone he.out.1 he.off i hi hz
      · obtain ⟨L1, L2, hL⟩ := List.append_of_mem hx
        have hB' := hb1.body
        have hperm : (tabBlk nb b :: setBlk ctrl t).Perm (tabBlk nb b :: x :: (L1 ++ L2)) := by
          rw [hL]
          exact List.perm_middle.cons _
        have hap := blk_apart (hB'.perm hperm)
        have hlx := hb1.body.at_.2.1.2.2 x (hb1.body.mem_live (List.mem_cons_of_mem _ hx))
        exact not_inRange_of_apart hl.2.1 hlx.2.1 hap (inBlks_single.mp hq) hp
  refine at119 hp hh1 he hS fin ⟨⟨hB2, hf2, fun p hp ↦ (hthru p hp).trans (hb1.old p hp)⟩, ⟨fun j hj ↦ ?_,
    fun i _ hfl ↦ absurd hfl RawTable.empty_not_full⟩, .fresh hpow'.succ (.inr (by omega))⟩
    ⟨hpow', hble, hcapb, hal hne⟩ ⟨(hsv.1 .r12 rfl).trans h12, (hsv.1 .r14 rfl).trans h14,
      (hsv.1 .r15 rfl).trans ((hm.regs .r15 _ rfl).trans h15)⟩ (h1.trans hpc1.2)
  have := hfill j (by omega) (hns j (by omega))
  rw [addr_add] at this
  exact this

/-- **The block's size, and `malloc`.** -/
theorem at77 (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt S0) (hset : MemsetSpec rt S0) (hh1 : HashOneSpec S0)
    (he : Ent rt S σ0 ctrl t m0) (hS : 128 + S0 ≤ S) (hb : BOk (t.items + 1) (reg st.data .r13))
    (hb4 : (reg st.data .r13).toNat < 4 * (t.items + 1) ∨ (reg st.data .r13).toNat ≤ 16)
    (fin : ∀ st σ nb b u l, Done rt S σ0 R ctrl t m0 σ nb b u l st.data → st.pc = Host.addrOf (k + 386) →
      Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st)
    (h : Base rt S σ0 R ctrl t m0 σ (setBlk ctrl t) (exA t) 8 st.data) (h15 : reg st.data .r15 = reg m0 .rdi)
    (hpc : st.pc = Host.addrOf (k + 77)) : Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st := by
  have hS' : 128 ≤ S := by omega
  have hsym : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have h94 : ∀ {st1 : MachineState}, Base rt S σ0 R ctrl t m0 σ (setBlk ctrl t) (exA t) 8 st1.data →
      2 ^ 59 ≤ (reg st.data .r13).toNat →
      st1.pc = Host.addrOf (k + 94) → Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st1 := fun hB1 h59 hpc1 ↦
    at94 hp he hS' hB1 rfl (he.table_big (by omega)) hpc1
  refine walkF hp he hS' h [(0, 0, 8)] rfl (Ws := []) (Rs := [(gotAddr "malloc", 8)]) (fun r hr ↦ ?_)
    .nil (fun _ h ↦ nomatch h) rfl rfl (j := 102) w77 hpc (by decide +kernel) trivial ⟨rfl, trivial⟩ (fun w hw ↦ ?_)
    trivial trivial (by decide +kernel) fun lf hlf st1 hh hB1 hoff ↦ ?_
  · rw [List.nil_append, List.mem_singleton] at hr
    subst hr
    exact slot_win he.pre h.body.at_ hsym
  · rw [List.mem_singleton] at hw
    subst hw
    exact slot_known h.body.at_ hsym
  rcases List.mem_cons.mp hlf with rfl | hlf
  · exact h94 (hB1 8 rfl) (mul_big (b := .reg .r13) hh.2.1.1) hh.2.2
  rcases List.mem_cons.mp hlf with rfl | hlf
  · obtain ⟨hm, hc, hpc1⟩ := hh
    obtain ⟨e, he1, he2⟩ := hb.1
    obtain ⟨z1, z2, z3, z4⟩ := size_eq (b := .reg .r13) (env := wenv 128 m0 [] [(gotAddr "malloc", 8)] st.data
      (Host.addrOf (k + 102)).toBitVec) he1 he2 hc.2.1
    have hbv : ((Sym.reg .r13).eval (wenv 128 m0 [] [(gotAddr "malloc", 8)] st.data
      (Host.addrOf (k + 102)).toBitVec)).toNat = (reg st.data .r13).toNat := rfl
    rw [hbv] at z1 z2 z3 z4
    have hdi : (reg st1.data .rdi).toNat = 25 * (reg st.data .r13).toNat + 16 :=
      (congrArg BitVec.toNat (hm.regs .rdi (sizeS (.reg .r13)) (by decide +kernel))).trans z4
    have hb1 := hB1 0 rfl
    refine Eventually.bind (Spec.apply (hmal σ) hpc1.1 ⟨hb1.body.rtPre he.pre he.ok.2.2 hb1.fr.rsp0 hS, by omega,
      (by call_rule hb1.fr.df)⟩) fun st2 ⟨h1, h2, ⟨σ1, ha⟩, h4⟩ ↦ ?_
    rw [hdi] at ha
    have hal : reg st2.data .rax ≠ 0 → (reg st2.data .rax).toNat % 16 = 0 := fun hne ↦ by
      rcases ha.2.1 with ⟨h0, -⟩ | ⟨-, -, h5, -⟩
      · exact absurd h0 hne
      · exact h5 4 (Nat.le_refl _) (by show 16 ≤ _; omega)
    have e' := Eff.of_allocated ha h4
    have hb2 := hb1.call he hS rfl e' h2 fun _ h ↦ h
    have hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := e'.post.1.1
    have e13 : reg st2.data .r13 = reg st.data .r13 := (hcs .r13 rfl).trans (hm.regs .r13 _ rfl)
    refine at102 hp hset hh1 he hS (b := (reg st.data .r13).toNat) (by rw [e13]; exact hb) (by rw [e13]) z1
      (fun st σ u l ↦ fin st σ _ _ u l) rfl hb2 hal ?_ ?_ ((hcs .r15 rfl).trans ((hm.regs .r15 _ rfl).trans h15))
      (h1.trans hpc1.2)
    · rw [hcs .rbx rfl]
      exact (congrArg BitVec.toNat (hm.regs .rbx _ rfl)).trans z3
    · refine (hcs .rbp rfl).trans ((hm.regs .rbp (offS (.reg .r13)) (by decide +kernel)).trans ?_)
      rw [← z2, ofNat_self]
  · rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨e, he1, he2⟩ := hb.1
    exact h94 (hB1 8 rfl) (size_big (b := .reg .r13) (env := wenv 128 m0 [] [(gotAddr "malloc", 8)] st.data
      (Host.addrOf (k + 102)).toBitVec) he1 he2 hh.2.1.2.1 hh.2.1.1) hh.2.2

/-- **The new number of buckets.** -/
theorem at33 (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt S0) (hset : MemsetSpec rt S0) (hh1 : HashOneSpec S0)
    (he : Ent rt S σ0 ctrl t m0) (hS : 128 + S0 ≤ S) (h12 : (reg st.data .r12).toNat = t.items + 1)
    (fin : ∀ st σ nb b u l, Done rt S σ0 R ctrl t m0 σ nb b u l st.data → st.pc = Host.addrOf (k + 386) →
      Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st)
    (h : Base rt S σ0 R ctrl t m0 σ (setBlk ctrl t) (exA t) 8 st.data) (h15 : reg st.data .r15 = reg m0 .rdi)
    (hpc : st.pc = Host.addrOf (k + 33)) : Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st := by
  have hS' : 128 ≤ S := by omega
  have hmask := he.mask_lt
  have hitems := he.items_eq
  have hcl := RawTable.capOf_lt t.mask
  refine walkF hp he hS' h [] rfl (Ws := []) (Rs := []) (fun _ h ↦ nomatch h)
    .nil (fun _ h ↦ nomatch h) rfl rfl (j := 0) w33 hpc (by decide +kernel) trivial trivial (fun _ h ↦ nomatch h)
    trivial trivial (by decide +kernel) fun lf hlf st1 hh hB1 hoff ↦ ?_
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- The table is not so large.
    have h1 := max_lt hh.2.1.1
    rw [show ((Sym.lit 2305843009213693951).eval (wenv 128 m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec)).toNat = 2 ^ 61 - 1 by
      show (BitVec.ofNat 64 2305843009213693951).toNat = _; decide] at h1
    have h2 : _ < (reg st.data .r12).toNat := h1
    omega
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- 15 entries or more.
    obtain ⟨hm, hc, hpc1⟩ := hh
    have h15' : 15 ≤ (reg st.data .r12).toNat := le64 (not_true hc.2.1)
    have e13 : reg st1.data .r13 = BinOp.apply .add .W64 (rB (reg st.data .r12)) (BitVec.ofNat 64 1) :=
      hm.regs .r13 (bigS (.reg .r12)) (by decide +kernel)
    refine at77 hp hmal hset hh1 he hS ?_ (.inl ?_) fin (hB1 8 rfl) ((hm.regs .r15 _ rfl).trans h15) hpc1 <;> rw [e13, ← h12]
    · exact bOk_big h15' (by omega)
    · exact big_lt h15' (by omega)
  · rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm, hc, hpc1⟩ := hh
    have h15' : (reg st.data .r12).toNat < 15 := lt64 (not_false hc.1)
    have e13 : reg st1.data .r13 = smallB (reg st.data .r12) := hm.regs .r13 (smallS (.reg .r12)) (by decide +kernel)
    refine at77 hp hmal hset hh1 he hS ?_ (.inr ?_) fin (hB1 8 rfl) ((hm.regs .r15 _ rfl).trans h15) hpc1 <;> rw [e13]
    · rw [← h12]
      exact bOk_small (by omega) h15'
    · exact small_le (by omega) h15'

/-- **The entry.** -/
theorem at0 (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt S0) (hset : MemsetSpec rt S0) (hfree : FreeSpec rt S0)
    (hh1 : HashOneSpec S0) (he : Ent rt S σ0 ctrl t m0) (hS : 128 + S0 ≤ S) :
    Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hS' : 128 ≤ S := by omega
  obtain ⟨R, hR⟩ := he.ok.2.1
  have hmask := he.mask_lt
  have hitems := he.items_eq
  have hcl := RawTable.capOf_lt t.mask
  have hB0 : Body rt σ0 (setBlk ctrl t) (Wr S m0) R m0 σ0 (setBlk ctrl t) m0 := Body.start he.pre hR
  have hwin : ∀ w ∈ [((reg m0 .rdi, 32) : Blk)], Win S m0 m0 w := fun w hw ↦ by
    rw [List.mem_singleton] at hw
    subst hw
    exact hdr_win he hB0
  -- The old mask and count.
  have e8 : (Sym.load 1 8 8).eval (wenv 128 m0 [(reg m0 .rdi, 32)] [] m0 (Host.addrOf (k + 0)).toBitVec) =
      BitVec.ofNat 64 t.mask := load_word rfl he.set.mask
  have e24 : (Sym.load 1 24 8).eval (wenv 128 m0 [(reg m0 .rdi, 32)] [] m0 (Host.addrOf (k + 0)).toBitVec) =
      BitVec.ofNat 64 t.items := load_word rfl he.set.items
  have n8 : ((Sym.load 1 8 8).eval (wenv 128 m0 [(reg m0 .rdi, 32)] [] m0
      (Host.addrOf (k + 0)).toBitVec)).toNat = t.mask := by
    rw [e8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have n24 : ((Sym.load 1 24 8).eval (wenv 128 m0 [(reg m0 .rdi, 32)] [] m0
      (Host.addrOf (k + 0)).toBitVec)).toNat = capOf t.mask := by
    rw [e24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hitems]
  refine wstep (Ws := [(reg m0 .rdi, 32)]) (Rs := []) (j := 0) hp w0 (st := ⟨m0, Host.addrOf (k + 0)⟩)
    (wenv_wf he.pre.1 hS' (hB0.stack he.pre he.ok.2.2) (fun r hr ↦ hwin r (by rwa [List.append_nil] at hr)) (List.pairwise_singleton _ _)
      fun _ _ _ h ↦ nomatch h) rfl (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩
    ⟨(BitVec.sub_add_cancel _ _).symm, (BitVec.add_zero _).symm, trivial⟩ trivial (fun _ h ↦ nomatch h) trivial trivial
    [(0, 0, 128)] (by decide +kernel) fun lf hlf st1 hh hk hs ↦ ?_
  have hB1 : Body rt σ0 (setBlk ctrl t) (Wr S m0) R m0 σ0 (setBlk ctrl t) st1.data :=
    hB0.leaf he.wr he.pre.1 hS' hwin hk hs (b := 128) rfl (Nat.le_refl _) (fun _ h ↦ .inl h) fun w hw p hp ↦ by
      rw [List.mem_singleton] at hw
      subst hw
      exact .inl (.inr hp)
  have hold : ∀ p, InRange (reg m0 .rdi) 32 p ∨ InBlks (setBlk ctrl t) p → st1.data.dmem.get? p = m0.dmem.get? p :=
    fun p hp ↦ hs p fun ⟨q, hq, x, sz, hx, h5, h6⟩ ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      have hx' : some (fr 128 m0, 128 + 8) = some (x, sz) := hx
      cases hx'
      have h2 := he.pre.1.1
      have h3 := he.pre.1.2.1
      simp only at h5 h6
      rw [fr_toNat he.pre.1 hS'] at h5 h6
      have hsc : scratchRet m0 S p := by
        rw [scratchRet_iff h2 h3]
        omega
      rcases hp with hp | hp
      · obtain ⟨i, hi, rfl⟩ := inRange_off hp
        exact (he.out.1.2.2 i hi).2 hsc
      · exact he.ok.2.2 p hp hsc
  have hfr : ∀ {S1 : SState}, Match (wenv 128 m0 [(reg m0 .rdi, 32)] [] m0 (Host.addrOf (k + 0)).toBitVec) S1
      st1.data → S1.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) → pushedOk 128 pu S1 = true →
      Fr 128 8 [] pu [] m0 st1.data := fun hm h1 h2 ↦
    Fr.start he.pre.1 hS' hwin he.ok.1.2.1 hm hs rfl h1 h2 rfl
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- The number of strings is not `2 ^ 64 - 1`.
    have h1 := congrArg BitVec.toNat (of_decide_eq_true (eq64.symm.trans hh.2.1.1))
    rw [inc_val n24 (by omega)] at h1
    exact absurd h1 (Nat.succ_ne_zero _)
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- The rehash in place: the table is full.
    exact absurd hh.2.1.1 (fun h ↦ Bool.false_ne_true ((not_in_place n8 hmask n24).symm.trans h))
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc1⟩ := hh
  have hlt : ∀ y : BitVec 64, y.toNat < 256 ^ 8 := fun y ↦ Nat.lt_of_lt_of_eq y.isLt (by decide)
  have w16 := word_written hm (r := 0) (o := 16) (n := 8) (b := fr 128 m0) (sz := 128 + 8) rfl (by decide)
    (v := .load 1 8 8) (by decide +kernel) (hlt _)
  have w32 := word_written hm (r := 0) (o := 32) (n := 8) (b := fr 128 m0) (sz := 128 + 8) rfl (by decide)
    (v := .load 1 24 8) (by decide +kernel) (hlt _)
  rw [e8] at w16
  rw [e24] at w32
  have hbase : Base rt S σ0 R ctrl t m0 σ0 (setBlk ctrl t) (exA t) 8 st1.data :=
    ⟨hB1, ((hfr hm rfl (by decide +kernel)).add w32).add w16, hold⟩
  refine at33 hp hmal hset hh1 he hS ?_ (fun st σ nb b u l h hpc ↦ at386 hp hfree he hS hR h hpc) hbase
    ((hm.regs .r15 _ rfl).trans (BitVec.add_zero _)) hpc1
  rw [hitems]
  exact (congrArg BitVec.toNat (hm.regs .r12 (sizeM (.load 1 24 8) (.load 1 8 8)) (by decide +kernel))).trans
    (sizeM_val n8 hmask n24)

/-- **`reserve_rehash` of the set of strings meets its contract**, with 128 bytes of stack besides its calls' `S0`. -/
theorem set_rehash_spec (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt S0) (hset : MemsetSpec rt S0) (hfree : FreeSpec rt S0)
    (hh1 : HashOneSpec S0) (hS : 128 + S0 ≤ S) : SetRehashSpec rt S := by
  rintro σ0 ctrl t m0 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rw [show Kraken.label! setRehashLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  exact at0 hp hmal hset hfree hh1 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ hS

#guard_axioms set_rehash_spec

end

end

end ProverAsm.Runtime.Topo.HashSet.Rehash
