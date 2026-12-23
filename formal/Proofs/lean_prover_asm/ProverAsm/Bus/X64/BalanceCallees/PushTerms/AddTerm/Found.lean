module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Out

/-!
# `leaf::add_term`: the term of the source found

`found_step`: the coefficient summed into element `j`; a nonzero sum is the return (`addTerm_set`),
a zero sum the removal, at `zl` (another last element, region 4) or `ze` (`j` the last).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Source addTerm swapRemove)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64.Coarsen (eq64 add64 sub64 load_usize df_leaf)
open ProverX64V3Clmul.Bus.LeafAddTerm

set_option Elab.async false

@[expose] public section

theorem or64 (x y : BitVec 64) : BinOp.apply .or .W64 x y = x ||| y := by
  simp [BinOp.apply, low, ext]

theorem sub1_ofNat {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 1 = BitVec.ofNat 64 (n - 1) := by
  have : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - 1) + BitVec.ofNat 64 1 := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [this, BitVec.add_sub_cancel]

/-- `exitOk`'s writes. -/
theorem ww_of_exit {fsz : Nat} {A : Cut} {Sy : SState} {a : Sym} {lim : List (Nat × Nat × Nat)}
    (h : exitOk fsz A Sy a lim = true) : writesWithin Sy lim = true := by
  simp only [exitOk, Bool.and_eq_true] at h; exact h.2

/-- **`add_term`'s return**, as `SpecOrStop` has it. -/
def Done [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (ts : Array Term) (t : Term) (tp : BitVec 64)
    (cap : Nat) (m0 : MachineData) (st' : MachineState) : Prop :=
  st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ AddTermPost rt S σ0 ts t tp cap m0 st'.data

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {ts : Array Term} {t : Term}
  {tp : BitVec 64} {cap : Nat} {m0 : MachineData}

/-- The last element, new at `zl` (region 4). -/
theorem last_fresh (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {g' : Nat → BitVec 64}
    (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 32) (h5 : g' 5 = reg m0 .rdi) (h4 : g' 4 = reg m0 .rsi)
    {j jl : Nat} (hj : j < jl) (hjl : jl < cap) (h28 : g' 28 = tp + BitVec.ofNat 64 (48 * j))
    (h33 : g' 33 = tp + BitVec.ofNat 64 (48 * jl)) {d : MachineData} (hk : Kept m0.dmem d.dmem) :
    Fresh2 m0 d (OutF σ0 S 32 m0 (Xb tp cap)) zl g' 4 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre.2.1
  obtain ⟨-, hmB, hnwB, -, hend⟩ := pre_buf hpre (by omega)
  obtain ⟨⟨hoR, -, -⟩, ⟨hoS, -, -⟩, ⟨hoB, -, -⟩, -, apRB, apSB⟩ := pre_regions hpre
  have hb : (tp + BitVec.ofNat 64 (48 * jl)).toNat = tp.toNat + 48 * jl := toNat_add_ofNat _ _ (by omega)
  have hb' : (tp + BitVec.ofNat 64 (48 * j)).toNat = tp.toNat + 48 * j := toNat_add_ofNat _ _ (by omega)
  have hreg : zl.regions g' = [(g' 17, 40), (g' 5, 24), (g' 4, 48), (g' 28, 48), (g' 33, 48)] := rfl
  intro r hr b n hbr
  have hr4 : r = 4 := by
    have := regions_lt (B := zl.toCut) hbr
    have : zl.rs.length = 5 := rfl
    omega
  subst hr4
  rw [hreg] at hbr
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbr
  obtain ⟨rfl, rfl⟩ := hbr
  rw [h33]
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega, fun r2 b2 n2 hne hb2 _ => ?_,
    fun h => absurd (by decide : 4 ∈ zl.born) h, fun _ i hi => .inl (.inr (.inr ?_))⟩
  · rw [addr_add]; exact hk _ (hmB _ (by omega))
  · unfold OffStack NoWrap Apart at hoR hoS hoB
    unfold Apart at apRB apSB ⊢
    rw [toNat_sub_ofNat hS0] at hoR hoS hoB
    rw [hreg] at hb2
    match r2, hb2 with
    | 0, hb2 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [h17, hb, toNat_sub_ofNat (by omega)]; omega
    | 1, hb2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [h5, hb]; omega
    | 2, hb2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [h4, hb]; omega
    | 3, hb2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [h28, hb, hb']; omega
    | 4, _ => exact absurd rfl hne
    | r2 + 5, hb2 => simp at hb2
  · unfold Xb
    rw [inRange_iff hnwB, addr_add, toNat_add_ofNat _ _ (by omega)]
    omega

/-- **At `found`**: the coefficient summed into element `j`; the return, or the removal of a zero sum. -/
theorem found_step (hp : Placed code k) (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k m0 σ0 S tp cap found (PFound rt σ0 m0 ts t tp cap) g st) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 ts t tp cap m0 st' ∨
      (∃ g', AtA k m0 σ0 S tp cap zl (PZl rt σ0 m0 ts t tp cap) g' st') ∨
      ∃ g', AtA k m0 σ0 S tp cap ze (PZe rt σ0 m0 ts t tp cap) g' st') st := by
  obtain ⟨⟨hdf, hσ, h0, ⟨e18, e19, e20⟩, ⟨e21, e22, e23⟩⟩, j, hj, e26, e28, heq, hn⟩ := hA.p
  obtain ⟨hle, h63⟩ := len_bound hpre
  have hcap : 0 < cap := by omega
  obtain ⟨hlive, -, hnwB, -, hend⟩ := pre_buf hpre hcap
  have hb3 : (found.envAt k g st.data).regions[3]? = some (tp + BitVec.ofNat 64 (48 * j), 48) := by
    rw [regs4 (c := found) (x := 28) rfl, e28]; rfl
  have hbt : (tp + BitVec.ofNat 64 (48 * j)).toNat = tp.toNat + 48 * j := elt_toNat hpre (by omega)
  have hT := elt_at hS hpre h0 hj
  have hl0 : (found.envAt k g st.data).load 3 24 8 = limbW ts[j].2 0 := by
    rw [load_usize hb3 (TermAt.limb hT (l := 0) (by decide)), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl1 : (found.envAt k g st.data).load 3 32 8 = limbW ts[j].2 1 := by
    rw [load_usize hb3 (TermAt.limb hT (l := 1) (by decide)), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl2 : (found.envAt k g st.data).load 3 40 8 = limbW ts[j].2 2 := by
    rw [load_usize hb3 (TermAt.limb hT (l := 2) (by decide)), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- the sum's limbs, as the code forms them
  have hs0 : BinOp.apply .xor .W64 (g 21) ((found.envAt k g st.data).load 3 24 8) = limbW (ts[j].2 + t.2) 0 := by
    rw [xor64, e21, hl0, limbW_add, BitVec.xor_comm]
  have hs1 : BinOp.apply .xor .W64 (g 22) ((found.envAt k g st.data).load 3 32 8) = limbW (ts[j].2 + t.2) 1 := by
    rw [xor64, e22, hl1, limbW_add, BitVec.xor_comm]
  have hs2 : BinOp.apply .xor .W64 ((found.envAt k g st.data).load 3 40 8) (g 23) = limbW (ts[j].2 + t.2) 2 := by
    rw [xor64, e23, hl2, limbW_add]
  have hzero : ∀ {b : Bool}, (SBool.not (.cmp .eq .W64 (.bin .or .W64 (.bin .or .W64
      (.bin .xor .W64 (.var 22) (.load 3 32 8)) (.bin .xor .W64 (.var 21) (.load 3 24 8)))
      (.bin .xor .W64 (.load 3 40 8) (.var 23))) (.lit 0))).eval (found.envAt k g st.data) = b →
      (ts[j].2 + t.2 = 0 ↔ b = false) := fun {b} h => by
    have h' : (!CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (BinOp.apply .or .W64
        (BinOp.apply .xor .W64 (g 22) ((found.envAt k g st.data).load 3 32 8))
        (BinOp.apply .xor .W64 (g 21) ((found.envAt k g st.data).load 3 24 8)))
        (BinOp.apply .xor .W64 ((found.envAt k g st.data).load 3 40 8) (g 23))) (BitVec.ofNat 64 0)) = b := h
    rw [hs0, hs1, hs2, or64, or64, eq64] at h'
    rw [eq_zero_iff, ← h']
    simp only [Bool.not_eq_false', beq_iff_eq, BitVec.or_eq_zero_iff]
    tauto
  -- a byte of element `j`'s coefficient is in the buffer, a live block
  have hinB : ∀ a, InLim (found.envAt k g st.data) [(3, 24, 48)] a →
      (tp + BitVec.ofNat 64 (48 * j)).toNat + 24 ≤ a.toNat ∧ a.toNat < (tp + BitVec.ofNat 64 (48 * j)).toNat + 48 :=
    fun a h => inLim_lohi hb3 h
  have hrt : ∀ {st' : MachineState} {Sy : SState}, Match (found.envAt k g st.data) Sy st'.data →
      writesWithin Sy [(3, 24, 48)] = true → RtIn rt σ0 m0 (Xb tp cap) σ0 st'.data := fun hm hw =>
    rtIn_write hpre hσ (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) fun a ha => by
      obtain ⟨h1, h2⟩ := hinB a ha
      exact .inr (.inr ⟨_, hlive, (inRange_iff hnwB).mpr ⟨by omega, by omega⟩⟩)
  have hmem : ∀ {st' : MachineState} {Sy : SState}, Match (found.envAt k g st.data) Sy st'.data →
      writesWithin Sy [(3, 24, 48)] = true → SameOutside m0.dmem st'.data.dmem
        (fun a => InRange (rspOf m0 - BitVec.ofNat 64 32) 40 a ∨
          InLim (found.envAt k g st.data) [(3, 24, 48)] a) := fun hm hw =>
    h0.trans (hm.sameOutside_within hA.wf hw)
  have hfx := hA.fixed
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wFound ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- a nonzero sum: the return
    have hc0 : ts[j].2 + t.2 ≠ 0 := fun h => by cases ((hzero hc.1).mp h)
    have hw := ww_of_exit found_exit
    obtain ⟨e1, e2, hpost⟩ := exit_post hS hpre hA rfl hm hpc found_exit (by decide) (hrt hm hw)
    have hd := hmem hm hw
    obtain ⟨hsz, hel⟩ := addTerm_set hj heq hn hc0
    obtain ⟨w0, w8, w16, -, hc63, hp0, hp8⟩ := pre_vec hpre
    have hvec : ∀ o, o + 8 ≤ 24 → ∀ i < 8, ¬(InRange (rspOf m0 - BitVec.ofNat 64 32) 40
        (reg m0 .rdi + BitVec.ofNat 64 (o + i)) ∨
        InLim (found.envAt k g st.data) [(3, 24, 48)] (reg m0 .rdi + BitVec.ofNat 64 (o + i))) :=
      fun o ho i hi h => by
        obtain ⟨ht, hf, hb⟩ := vec_toNat hS hpre (i := o + i) (by omega)
        rcases h with h | h
        · exact hf h
        · obtain ⟨h1, h2⟩ := hinB _ h
          exact hb (48 * j + (24 + ((reg m0 .rdi).toNat + (o + i) - (tp.toNat + 48 * j + 24)))) (by omega)
            (by omega)
    have helt : ∀ i < ts.size, ∀ b < 48, i ≠ j → ¬(InRange (rspOf m0 - BitVec.ofNat 64 32) 40
        (tp + BitVec.ofNat 64 (48 * i + b)) ∨
        InLim (found.envAt k g st.data) [(3, 24, 48)] (tp + BitVec.ofNat 64 (48 * i + b))) :=
      fun i hi b hb hij h => by
        rcases h with h | h
        · exact buf_not_frame hS hpre (by omega) h
        · obtain ⟨h1, h2⟩ := hinB _ h
          rw [hbt, elt_toNat hpre (n := 48 * i + b) (by omega)] at h1 h2
          rcases Nat.lt_or_gt_of_ne hij with h' | h' <;> omega
    refine .done _ (.inl ⟨e1, e2, σ0, tp, cap, hpost, (df_leaf hm).trans hdf, fun b hb _ => hb,
      vec_notOwned hpre, ?_, ?_, .inr hlive, .inl rfl⟩)
    · refine termsAt_of (cap' := cap) ?_ (usize_keep hd w8 (hvec 8 (by omega))) ?_ (by omega) (by omega) hp0 hp8
        fun i hi => ?_
      · exact ProverAsm.Bus.X64.UsizeAt.of_eq w0 fun i hi => hd _ fun h =>
          hvec 0 (by omega) i hi (by rwa [Nat.zero_add])
      · rw [hsz]; exact usize_keep hd w16 (hvec 16 (by omega))
      · obtain ⟨hi', he⟩ := hel i (by omega)
        rw [he]
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl, ← heq]
          refine TermAt.with_coef (pre_elt hpre hj) (fun b hb => hd _ fun h => ?_) ?_
          · rcases h with h | h
            · exact buf_not_frame hS hpre (i := 48 * i + b) (by omega) (by rwa [off, addr_add] at h)
            · obtain ⟨h1, h2⟩ := hinB _ h
              rw [off, addr_add, hbt, elt_toNat hpre (n := 48 * i + b) (by omega)] at h1
              omega
          · refine eBytes_of fun l hl b hb => ?_
            have hw3 := found_w
            have ha : ∀ o, off (off tp (48 * i)) 24 + BitVec.ofNat 64 (o + b) =
                tp + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 (24 + o) + BitVec.ofNat 64 b := fun o => by
              simp only [off, addr_add]; congr 2; omega
            rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
            · rw [ha]
              exact (ProverAsm.Bus.X64.word_at hm hb3 (off := 24) (by decide) hw3.1 b hb).trans
                (congrArg _ (congrArg (Sym.byteOf · b) hs0))
            · rw [ha]
              exact (ProverAsm.Bus.X64.word_at hm hb3 (off := 32) (by decide) hw3.2.1 b hb).trans
                (congrArg _ (congrArg (Sym.byteOf · b) hs1))
            · rw [ha]
              exact (ProverAsm.Bus.X64.word_at hm hb3 (off := 40) (by decide) hw3.2.2 b hb).trans
                (congrArg _ (congrArg (Sym.byteOf · b) hs2))
        · rw [ite_eq_right hij]
          exact elt_keep hpre hd (by omega) fun b hb => helt i (by omega) b hb hij
    · exact ProverAsm.Bus.X64.UsizeAt.of_eq w0 fun i hi => hd _ fun h =>
        hvec 0 (by omega) i hi (by rwa [Nat.zero_add])
  · -- a zero sum: the removal
    have hc0 : ts[j].2 + t.2 = 0 := (hzero hc.1).mpr rfl
    have hw := ww_of_edge found_ze
    have hσ' := hrt hm hw
    have hd := hmem hm hw
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hcoef : SameOutside m0.dmem st'.data.dmem (fun a => InRange (rspOf m0 - BitVec.ofNat 64 32) 40 a ∨
        InRange (tp + BitVec.ofNat 64 (48 * j + 24)) 24 a) :=
      hd.mono fun a h => h.imp id fun h => by
        obtain ⟨h1, h2⟩ := hinB a h
        rw [inRange_iff (by rw [elt_toNat hpre (by omega)]; omega), elt_toNat hpre (by omega)]
        omega
    have hlast : (lastA).eval (found.envAt k g st.data) = tp + BitVec.ofNat 64 (48 * (ts.size - 1)) := by
      show BinOp.apply .add .W64 (g 18) ((times48 (.bin .sub .W64 (.var 19) (.lit 1))).eval _) = _
      rw [add64, e18, times48_eval (j := ts.size - 1) (by
        show BinOp.apply .sub .W64 (g 19) (BitVec.ofNat 64 1) = _
        rw [sub64, e19, sub1_ofNat (by omega) (by omega)]) (by omega)]
    rcases Nat.lt_or_ge (j + 1) ts.size with hj1 | hj1
    · -- another last element: `zl`
      have hP : PZl rt σ0 m0 ts t tp cap (gOf σLast (found.envAt k g st.data)) st'.data :=
        ⟨(df_leaf hm).trans hdf, hσ', ⟨e18, e19, e20⟩, j, hj, e26, e28, heq, hn, hc0, ⟨hj1, hlast⟩, hcoef⟩
      exact .done _ (.inr (.inl ⟨_, hA.next (B := zl) hm hpc found_zl
        (last_fresh (g' := gOf σLast (found.envAt k g st.data)) hS hpre (show g 17 = _ from base17 hA) (hfx.regs .rdi) (hfx.regs .rsi) (j := j) (jl := ts.size - 1)
          (by omega) (by omega) e28 hlast hk)
        (fun q hq => by
          simp only [zl, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · show BinOp.apply .add .W64 (g 18) ((times48 (.var 26)).eval (zl.envAt k
              (gOf σLast (found.envAt k g st.data)) st'.data)) = _ + BitVec.ofInt 64 0
            rw [add64, e18, times48_eval (x := .var 26)
              (env := zl.envAt k (gOf σLast (found.envAt k g st.data)) st'.data) e26 (by omega),
              show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
            exact e28.symm
          · show (lastA).eval (found.envAt k g st.data) = _ + BitVec.ofInt 64 0
            rw [hlast, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
              Env.base_eq (b := gOf σLast (found.envAt k g st.data) 33) (n := 48) rfl]
            exact hlast.symm)
        (fun q hq => by cases hq)
        (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) found_cov_zl h)) .inr) hP⟩))
    · -- the last element: `ze`
      have hjl : j + 1 = ts.size := by omega
      have hP : PZe rt σ0 m0 ts t tp cap (gOf [] (found.envAt k g st.data)) st'.data :=
        ⟨(df_leaf hm).trans hdf, hσ', ⟨e18, e19, e20⟩, j, hj, e26, e28, heq, hn, hc0, hjl, hcoef⟩
      exact .done _ (.inr (.inr ⟨_, hA.next (B := ze) hm hpc found_ze (fresh2_none (by decide))
        (fun q hq => by
          simp only [ze, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · show BinOp.apply .add .W64 (g 18) ((times48 (.var 26)).eval (ze.envAt k
              (gOf [] (found.envAt k g st.data)) st'.data)) = _ + BitVec.ofInt 64 0
            rw [add64, e18, times48_eval (x := .var 26)
              (env := ze.envAt k (gOf [] (found.envAt k g st.data)) st'.data) e26 (by omega),
              show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
            exact e28.symm
          · show (lastA).eval (found.envAt k g st.data) = _ + BitVec.ofInt 64 0
            rw [hlast, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show ts.size - 1 = j by omega]
            exact e28.symm)
        (fun q hq => by cases hq)
        (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) found_cov_ze h)) .inr) hP⟩))

end

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm
