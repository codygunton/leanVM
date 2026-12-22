module

public import ProverAsm.Layout.Jobs.Counters.Task
public import ProverX64V3Clmul.Pool.GPowers.Trampoline
public import ProverX64V3Clmul.Pool.Fixups.Claim

/-!
# A slot of the bytecode counters' trampoline (x86-64)

`slot_step`: from slot `j` of task `t`'s chunk (`L9`, directive `74`, `SlotAt`), slot `i = w·t + j`:
- `i` past `bytecode_count`'s length, or its count past `gpow`'s: a panic (`AtStop`);
- else the slot written, `gpow[bytecode_count[i]]`'s word (`filled_step`), then the next slot
  (`SlotAt` at `j + 1`), the next task's head (`At` at `t + 1`) or, after the claim's last task,
  the `ret` (`RetPost`, `ret_post`).

Each case runs a walk from `74` in its environment: `wSlotOut` (the trace's `bytecode_count` and
`gpow`'s `Vec`), `wSlotBad` (and the count), `wSlot` (and `gpow`'s word and the slot, written).
-/

namespace ProverAsm.Layout.Jobs.Counters

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Witness.Closure5Closure3Closure0
open ProverX64V3Clmul.Pool.Fixups (load_eval wordAt_lt apart_of_bytes)
open ProverX64V3Clmul.Pool.GPowers (ult_ofNat symByteOf_eq stackOk_mono)
open ProverAsm.Runtime (WordAt Claim AtStop stopEntries scratch scratchRet)
open ProverAsm.Contract.Layout LeanVM.Parameters ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

public section

variable {m : MachineData} {y : CountersEnv} {w n : Nat} {gpow : Array K} {bc : Array Nat} {S : Nat}
  {De : DataMem}

/-! ## Memory -/

/-- A column byte's offset: `colOff` of the one column. -/
theorem colOff_one (q : BitVec 64) : colOff [y.base] 0 q = (q - y.base).toNat := rfl

/-- **The slot's word written**: the words to `hi + 1`. -/
theorem filled_step {lo hi : Nat} {d d' : DataMem} (hF : Filled y gpow bc m lo hi d) (hlh : lo ≤ hi)
    (hn : hi < n) (hnw : NoWrap y.base (8 * n))
    (hd : ∀ q, ¬ InFrame m q → d'.get? q =
      if (q - (y.base + BitVec.ofNat 64 (8 * hi))).toNat < 8 then
        some (Sym.byteOf (cval gpow bc 0 hi) (q - (y.base + BitVec.ofNat 64 (8 * hi))).toNat)
      else d.get? q) :
    Filled y gpow bc m lo (hi + 1) d' := by
  intro q hq
  unfold NoWrap at hnw
  rw [hd q hq]
  have hx : ∀ x : BitVec 64, (x - (y.base + BitVec.ofNat 64 (8 * hi))).toNat < 8 ↔
      8 * hi ≤ (x - y.base).toNat ∧ (x - y.base).toNat < 8 * hi + 8 := fun x ↦ by
    constructor <;> intro h <;> bv_omega
  by_cases h8 : (q - (y.base + BitVec.ofNat 64 (8 * hi))).toNat < 8
  · obtain ⟨h1, h2⟩ := (hx q).mp h8
    have he : (q - (y.base + BitVec.ofNat 64 (8 * hi))).toNat = (q - y.base).toNat - 8 * hi := by
      bv_omega
    have hin : InWordsOf [y.base] lo (hi + 1) 0 q := ⟨by simp, by rw [colOff_one]; omega,
      by rw [colOff_one]; omega⟩
    rw [ite_eq_left h8, ite_eq_left hin, wordsByte, colOff_one, he, symByteOf_eq]
    congr 2
    · show cval gpow bc 0 hi = cval gpow bc 0 _
      congr 1; omega
    · omega
  · rw [ite_eq_right h8, hF q hq]
    have hiff : InWordsOf [y.base] lo hi 0 q ↔ InWordsOf [y.base] lo (hi + 1) 0 q := by
      simp only [InWordsOf, colOff_one]
      have := (hx q).not.mp h8
      omega
    by_cases hw : InWordsOf [y.base] lo hi 0 q
    · rw [ite_eq_left hw, ite_eq_left (hiff.mp hw)]
    · rw [ite_eq_right hw, ite_eq_right (fun h ↦ hw (hiff.mpr h))]

/-- **Memory after a leaf that writes the slot** (region 5, at `b`): the slot's bytes the word's,
every other byte the leaf's entry's. -/
theorem get?_slot [Kraken.Labels] {env : Env} {S' : SState} {st : MachineData} (hm : Match env S' st)
    (hwf : env.WFRo) {b : BitVec 64} (hr : env.regions[5]? = some (b, 8)) (hmem : S'.mem = slotMem)
    (q : BitVec 64) :
    st.dmem.get? q = if (q - b).toNat < 8 then some (Sym.byteOf ((Sym.load 4 0 8).eval env) (q - b).toNat)
      else env.mem0.get? q := by
  have hnw := hwf.noWrap 5 b 8 hr
  split
  · rename_i h
    have hq : b + BitVec.ofNat 64 (q - b).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [← hq, hm.mem 5 b 8 hr _ h, hq]
    unfold memByte
    rw [hmem]
    simp only [slotMem, findWrite, h, Nat.zero_le, and_self, ↓reduceIte, Nat.sub_zero]
  · rename_i h
    refine hm.get?_mem0_ro hwf fun ⟨w', hw', b', sz, hbs, h1, h2⟩ ↦ h ?_
    rw [hmem] at hw'
    simp only [slotMem, List.mem_singleton] at hw'
    subst hw'
    rw [hr] at hbs
    cases hbs
    simp only at h1 h2
    bv_omega

/-! ## The `ret` -/

/-- **The `ret`** after the claim's last task: `RetPost`, the frame's pushes popped. -/
theorem ret_post [Host] {k : Nat} (hC : Ctx m y w n gpow bc S De) {c : Claim}
    {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {st : MachineData}
    (hhi : ∀ j, 8 ≤ j → j < 56 → st.dmem.get? (fr m j) = De.get? (fr m j)) (hrbp : reg st .rbp = reg m .rbp)
    {S1 : SState} {ws : List Write} (hpop : popped S1 ws = true) {st' : MachineState}
    (hm : Match (cenv m st rs ro vars ret) S1 st'.data)
    (hpc : Stop.Ok (cenv m st rs ro vars ret) k st' (.ret (.load 0 48 8)))
    (hF : Filled y gpow bc m (c.start * w) (min (c.stop * w) n) st'.data.dmem)
    (hhi' : ∀ j, 8 ≤ j → j < 56 → st'.data.dmem.get? (fr m j) = De.get? (fr m j))
    (hkept : Kept m.dmem st'.data.dmem) (hdf : st'.data.df = m.df) :
    RetPost m y w n gpow bc S c st' := by
  simp only [popped, Bool.and_eq_true, beq_iff_eq] at hpop
  obtain ⟨⟨⟨⟨⟨⟨⟨hrsp, hrbx⟩, hr12⟩, hr13⟩, hr14⟩, hr15⟩, hrbp'⟩, -⟩ := hpop
  have h48 : 48 ≤ (rspOf m).toNat := by have := hC.stk.1; have := hC.hS; omega
  have hb := ProverX64V3Clmul.Calib.stackBelow_toNat (m0 := m) h48
  have hnf := hC.nf
  unfold NoWrap at hnf
  have hS0 : 48 ≤ S := hC.hS
  have hS1 : S ≤ (rspOf m).toNat := hC.stk.1
  have hS2 : (rspOf m).toNat + 8 ≤ 2 ^ 64 := hC.stk.2.1
  have hbS := ProverX64V3Clmul.Calib.stackBelow_toNat (m0 := m) hC.stk.1
  have hnwS : NoWrap (stackBelow m S) (S + 8) := by unfold NoWrap; rw [hbS]; omega
  have hnwS' : NoWrap (stackBelow m S) S := by unfold NoWrap; rw [hbS]; omega
  -- The saved words, `De`'s.
  have hword : ∀ x ∈ savedAt, (Sym.load 0 x.2 8).eval (cenv m st rs ro vars ret) = reg m x.1 := by
    intro x hx
    have hw := (hC.saved x hx).of_agree (d' := st.dmem) fun i hi ↦ by
      rw [ProverAsm.Runtime.add_ofNat_ofNat _ rfl]
      have : 8 ≤ x.2 ∧ x.2 + 8 ≤ 48 := by
        simp only [savedAt, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
      exact hhi _ (by omega) (by omega)
    rw [load_ptr (x := reg m x.1) hw]
  have hret : ∀ j < 8, st.dmem.get? (rspOf m + BitVec.ofNat 64 j) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 j) := fun j hj ↦ by
    have e := ProverX64V3Clmul.Calib.frame_add (m0 := m) 48 j
    have h1 := hhi (48 + j) (by omega) (by omega)
    simp only [fr] at h1
    rw [e] at h1
    exact h1.trans (hC.ret j hj)
  have hstk48 : StackOk m 48 := stackOk_mono hC.stk hS0
  have hcnw : ∀ c ∈ [y.base], NoWrap c (8 * n) := fun c hc ↦ ((inv_out hC.inv).1 c hc).2
  refine ⟨?_, ?_, fun p hp ↦ ?_, ⟨fun r hr ↦ ?_, hkept⟩, hdf⟩
  · have := ProverX64V3Clmul.Calib.load_ret (rest := rs) hstk48 hret
    rw [hpc]
    exact this
  · refine (hm.regs .rsp _ hrsp).trans ?_
    show stackBelow m 48 + BitVec.ofInt 64 56 = _
    rw [show BitVec.ofInt 64 56 = BitVec.ofNat 64 (48 + 8) from rfl, ProverX64V3Clmul.Calib.frame_add]
  · by_cases hf : InFrame m p
    · -- The return address: `De`'s, `m`'s, outside the column.
      have hpf := hf
      unfold InFrame at hpf
      rw [inRange_iff hC.nf, hb] at hpf
      have hns : ¬ ((rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat) := fun h' ↦ hp (by
        unfold scratch
        rw [show rspOf m - BitVec.ofNat 64 S = stackBelow m S from rfl, inRange_iff hnwS', hbS]
        omega)
      have hj : fr m (48 + (p.toNat - (rspOf m).toNat)) = p := by
        simp only [fr]
        rw [ProverX64V3Clmul.Calib.frame_add]
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
      have hsr : scratchRet m S p := by
        unfold scratchRet
        rw [show rspOf m - BitVec.ofNat 64 S = stackBelow m S from rfl, inRange_iff hnwS, hbS]
        omega
      have hcol : ∀ k', ¬ InWordsOf [y.base] (c.start * w) (min (c.stop * w) n) k' p := fun k' hk' ↦ by
        have hk0 : k' = 0 := by have := hk'.1; simp at this; omega
        subst hk0
        exact hC.stkJ p hsr ⟨_, List.mem_cons_self, hk'.inRange (Nat.min_le_right _ _)⟩
      rw [get?_wordsEff_not hcnw c m.dmem hcol, ← hj, hhi' _ (by omega) (by omega)]
      simp only [fr]
      rw [ProverX64V3Clmul.Calib.frame_add]
      exact hC.ret _ (by omega)
    · rw [hF p hf]
      by_cases hw : InWordsOf [y.base] (c.start * w) (min (c.stop * w) n) 0 p
      · rw [ite_eq_left hw, get?_wordsEff_of hcnw (by simp) c m.dmem hw]
      · rw [ite_eq_right hw, get?_wordsEff_not hcnw c m.dmem fun k' hk' ↦ by
          have hk0 : k' = 0 := by have := hk'.1; simp at this; omega
          exact hw (hk0 ▸ hk')]
  · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact (hm.regs .rbx _ hrbx).trans (hword (.rbx, 8) (by simp [savedAt]))
    · exact (hm.regs .rbp _ hrbp').trans hrbp
    · exact (hm.regs .r12 _ hr12).trans (hword (.r12, 16) (by simp [savedAt]))
    · exact (hm.regs .r13 _ hr13).trans (hword (.r13, 24) (by simp [savedAt]))
    · exact (hm.regs .r14 _ hr14).trans (hword (.r14, 32) (by simp [savedAt]))
    · exact (hm.regs .r15 _ hr15).trans (hword (.r15, 40) (by simp [savedAt]))


/-! ## Panics -/

/-- A walk to a call of a stop entry reaches it. -/
theorem panic_of [Host] {k : Nat} (hp : Placed code k) {i j : Nat} {l : Label} {S0 : SState}
    (hw : run code (jumpTable code) cuts i frameS = some [⟨[], S0, .call l j⟩])
    (hl : l ∈ stopEntries) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hrsp : rspOf st.data = stackBelow m 40) (hf : Mapped st.data.dmem (stackBelow m 48) 56)
    (hnf : NoWrap (stackBelow m 48) 56) : Eventually (step1 Host.exe) AtStop st := by
  let env := cenv m st.data [] [] (fun _ ↦ 0) (Host.addrOf (k + j)).toBitVec
  have hwf : env.WFRo := cenv_wf hf hnf (by simp) fun _ _ _ _ _ _ _ _ he _ ↦ by simp at he
  have hm : Match env frameS st.data :=
    match_ofMachine_ro (ro := []) ⟨rfl, trivial⟩ ⟨cenv_rsp hrsp, trivial⟩ trivial trivial trivial
  exact walk_then hp hw hwf ⟨rfl, trivial⟩ hpc hm ⟨fun st' ⟨_, _, hpc'⟩ ↦ .done _ ⟨l, hl, hpc'.1⟩, trivial⟩

/-- **A panic block reaches a stop entry**: `97`, `102` (`panic_bounds_check`), `106`
(`panic_const_div_by_zero`). -/
theorem panic_spec [Host] {k : Nat} (hp : Placed code k) {i : Nat} (hi : i ∈ panics) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hrsp : rspOf st.data = stackBelow m 40)
    (hf : Mapped st.data.dmem (stackBelow m 48) 56) (hnf : NoWrap (stackBelow m 48) 56) :
    Eventually (step1 Host.exe) AtStop st := by
  simp only [panics, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact panic_of hp wP97_eq (by simp [stopEntries]) hpc hrsp hf hnf
  · exact panic_of hp wP102_eq (by simp [stopEntries]) hpc hrsp hf hnf
  · exact panic_of hp wP106_eq (by simp [stopEntries]) hpc hrsp hf hnf

/-- A panic leaf of a walk: the machine at a panic block, RSP at the frame's offset `8`. -/
theorem panic_leaf [Host] {k : Nat} (hp : Placed code k) {i : Nat} (hi : i ∈ panics)
    {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {st : MachineData} (hwf : (cenv m st rs ro vars ret).WFRo) (hf : Mapped st.dmem (stackBelow m 48) 56)
    (hnf : NoWrap (stackBelow m 48) 56) {S' : SState} (hrsp : S'.reg .rsp = some (.ptr 0 8))
    {st' : MachineState} (hm : Match (cenv m st rs ro vars ret) S' st'.data)
    (hpc : st'.pc = Host.addrOf (k + i)) {R : MachineState → Prop} (hR : ∀ s, AtStop s → R s) :
    Eventually (step1 Host.exe) R st' :=
  (panic_spec hp hi hpc (leaf_rsp hm hrsp) (leaf_frame hm hwf hf) hnf).mono hR

/-! ## A slot -/

/-- A byte of a sub-range of a range: in the range. -/
theorem inRange_sub {a b q : BitVec 64} {o M N : Nat} (hb : b = a + BitVec.ofNat 64 o) (hoM : o + M ≤ N)
    (h : InRange b M q) : InRange a N q := by
  unfold InRange at *
  subst hb
  bv_omega

/-- A byte in a range apart from another is not in that one. -/
theorem not_inRange_of_apart {a b q : BitVec 64} {n k : Nat} (hap : Apart a n b k) (ha : NoWrap a n)
    (hb : NoWrap b k) (h : InRange a n q) : ¬ InRange b k q := by
  unfold Apart NoWrap InRange at *
  bv_omega

section
variable [Host] {k : Nat}

/-- What a slot leaves: a panic, the claim's `ret`, or the next task's head. -/
@[expose] def SlotEnd (m : MachineData) (y : CountersEnv) (w n : Nat) (gpow : Array K) (bc : Array Nat) (S : Nat)
    (De : DataMem) (c : Claim) (t : Nat) (st' : MachineState) : Prop :=
  AtStop st' ∨ RetPost m y w n gpow bc S c st' ∨
    (st'.pc = Host.addrOf (k + 21) ∧ t + 1 < c.stop ∧
      At m y w n gpow bc De c (t + 1) ((t + 1) * w) st'.data)

/-- **The slots of task `t` from `j`**: each written, then the next task's head, the `ret` or a
panic. -/
theorem slots (hp : Placed code k) (hC : Ctx m y w n gpow bc S De) {c : Claim} {t : Nat}
    (hcs : c.start ≤ t) (htc : t < c.stop) (hstop : c.stop ≤ (n + w - 1) / w) :
    ∀ L' j (st : MachineState), min w (n - t * w) - j = L' + 1 → st.pc = Host.addrOf (k + 74) →
      SlotAt m y w n gpow bc De c t j st.data →
      Eventually (step1 Host.exe) (SlotEnd (k := k) m y w n gpow bc S De c t) st
  | L', j, st, hL, hpc, hS => by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨hcb, hcw, hcn, hcv⟩, hw0, ⟨gcap, hgc, hgp, hgs, -⟩, hks,
      ⟨bcap, hbc0, hbp, hbl, -⟩, hu32, hout⟩ := hC.inv
    have h := hS.at_
    have hnt : t < (n + w - 1) / w := by omega
    have htw : t * w < n := mul_lt_of_lt_tasks hw0 hnt
    -- The slot `i`.
    have hi : t * w + j < n := by omega
    have mgp : (y.gp, 24) ∈ countersReads y gpow bc := List.mem_of_getElem? (i := 8) rfl
    have mgb : (y.gb, 8 * gpow.size) ∈ countersReads y gpow bc := List.mem_of_getElem? (i := 9) rfl
    have mtr : (off y.tr 192, 24) ∈ countersReads y gpow bc := by
      exact List.mem_of_getElem? (i := 10) rfl
    have mbb : (y.bb, 4 * bc.size) ∈ countersReads y gpow bc := List.mem_of_getElem? (i := 11) rfl
    have hcol := (inv_out hC.inv).1 y.base (List.mem_singleton_self _)
    have hcnw : NoWrap y.base (8 * n) := hcol.2
    have hn61 : 8 * n ≤ 2 ^ 64 := by have := hcnw; unfold NoWrap at this; omega
    -- The words, the entry's.
    have e8 : off y.tr 192 + BitVec.ofNat 64 8 = off (off y.tr 192) 8 := rfl
    have e16 : off y.tr 192 + BitVec.ofNat 64 16 = off (off y.tr 192) 16 := rfl
    have wbb : WordAt st.data.dmem (off y.tr 192 + BitVec.ofNat 64 8) 8 y.bb.toNat :=
      h.word hC mtr (by decide) (UsizeAt.wordAt hbp)
    have wbl : WordAt st.data.dmem (off y.tr 192 + BitVec.ofNat 64 16) 8 bc.size :=
      h.word hC mtr (by decide) (UsizeAt.wordAt hbl)
    have wgb : WordAt st.data.dmem (y.gp + BitVec.ofNat 64 8) 8 y.gb.toNat :=
      h.word hC mgp (by decide) (UsizeAt.wordAt hgp)
    have wgs : WordAt st.data.dmem (y.gp + BitVec.ofNat 64 16) 8 gpow.size :=
      h.word hC mgp (by decide) (UsizeAt.wordAt hgs)
    have hrsp0 : reg st.data .rsp = (Sym.ptr 0 8).eval (cenv m st.data [] []) := cenv_rsp h.rsp
    have hbcs : bc.size ≤ 2 ^ 62 := by
      have := inv_readNoWrap hC.inv mbb; unfold NoWrap at this; omega
    have hgs64 : gpow.size ≤ 2 ^ 61 := by
      have := inv_readNoWrap hC.inv mgb; unfold NoWrap at this; omega
    have hrdi : reg st.data .rdi = BitVec.ofNat 64 (t * w + j) := hS.rdi
    have hcOut : ∀ env : Env, env.regs = (fun r ↦ reg st.data r) →
        cOut.eval env = decide (bc.size ≤ t * w + j) := fun env he ↦ by
      simp only [cOut, SBool.eval, Sym.eval, he, hrdi, hS.rax]
      rw [ult_ofNat (by omega) (by omega)]
      by_cases hh : t * w + j < bc.size
      · simp only [hh, decide_true, Bool.not_true, Nat.not_le.mpr hh, decide_false]
      · simp only [hh, decide_false, Bool.not_false, Nat.not_lt.mp hh, decide_true]
    by_cases hiB : t * w + j < bc.size
    swap
    · -- `bytecode_count`'s index out of bounds: the panic.
      let env := cenv m st.data [(off y.tr 192 + BitVec.ofNat 64 8, 16), (y.gp + BitVec.ofNat 64 8, 16)] [1, 2]
      have hwf : env.WFRo := by
        refine cenv_wf h.frame hC.nf ?_ fun r r' h1 hr _ _ _ _ he _ ↦ ?_
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨h.region hC mtr rfl (by decide) (by decide)
              (mapped_cat (x := 8) (UsizeAt.mapped hbp) (by rw [show off y.tr 192 + BitVec.ofNat 64 8 +
                BitVec.ofNat 64 8 = off (off y.tr 192) 16 by rw [BitVec.add_assoc]; rfl]; exact UsizeAt.mapped hbl)),
            h.region hC mgp rfl (by decide) (by decide)
              (mapped_cat (x := 8) (UsizeAt.mapped hgp) (by rw [show y.gp + BitVec.ofNat 64 8 +
                BitVec.ofNat 64 8 = off y.gp 16 by rw [BitVec.add_assoc]; rfl]; exact UsizeAt.mapped hgs))⟩
        · exfalso
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          have := (List.getElem?_eq_some_iff.mp he).1
          simp only [List.length_cons, List.length_nil] at this
          omega
      have hm : Match env slotOutS st.data :=
        match_ofMachine_ro (ro := [1, 2]) ⟨rfl, rfl, rfl, trivial⟩
          ⟨cenv_rsp h.rsp, cenv_ptr (r := 0) rfl (by
              show reg st.data .r15 = _
              rw [hS.r15, off, BitVec.add_assoc, BitVec.add_assoc]
              exact (BitVec.add_right_eq_self.mpr (by decide)).symm),
            cenv_ptr (r := 1) rfl (by
              show reg st.data .rdx = _
              rw [hS.rdx, BitVec.add_assoc]
              exact (BitVec.add_right_eq_self.mpr (by decide)).symm), trivial⟩ trivial trivial trivial
      have hc : cOut.eval env = true := by rw [hcOut env rfl]; simpa using hiB
      refine walk_then hp wSlotOut_eq hwf (by simp [AllOf, Stop.RetOk]) hpc hm
        ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ panic_leaf hp (by decide) hwf h.frame hC.nf wSlotOut_S0 hm1 hpc1
          fun _ h ↦ .inl h,
          fun _ ⟨_, hc1, _⟩ ↦ absurd (hc1.1.symm.trans hc) (by decide), trivial⟩
    -- The count `bc[i]` at `bb + 4i`.
    have wcnt : WordAt st.data.dmem (y.bb + BitVec.ofNat 64 (4 * (t * w + j))) 4 bc[t * w + j] :=
      h.word hC mbb (by omega) (hu32 _ hiB)
    have hcnt64 : bc[t * w + j] < 2 ^ 32 := by have := wordAt_lt wcnt; omega
    have rbl : Mapped m.dmem (off y.tr 192 + BitVec.ofNat 64 8) 16 :=
      mapped_cat (x := 8) (UsizeAt.mapped hbp) (by
        rw [show off y.tr 192 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = off (off y.tr 192) 16 by
          rw [BitVec.add_assoc]; rfl]
        exact UsizeAt.mapped hbl)
    have rgp : Mapped m.dmem (y.gp + BitVec.ofNat 64 8) 16 :=
      mapped_cat (x := 8) (UsizeAt.mapped hgp) (by
        rw [show y.gp + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = off y.gp 16 by rw [BitVec.add_assoc]; rfl]
        exact UsizeAt.mapped hgs)
    have rcnt : Mapped m.dmem (y.bb + BitVec.ofNat 64 (4 * (t * w + j))) 4 := (hu32 _ hiB).1
    have lbb : ∀ env : Env, env.mem0 = st.data.dmem → env.base 1 = off y.tr 192 + BitVec.ofNat 64 8 →
        env.load 1 0 8 = y.bb := fun env he hb ↦ load_ptr (by rw [he, hb, BitVec.add_zero]; exact wbb)
    have hbcA : ∀ env : Env, env.mem0 = st.data.dmem → env.base 1 = off y.tr 192 + BitVec.ofNat 64 8 →
        env.regs = (fun r ↦ reg st.data r) →
        bcAddr.eval env = y.bb + BitVec.ofNat 64 (4 * (t * w + j)) := fun env he hb hr ↦ by
      simp only [bcAddr, Sym.eval, hr, hrdi]
      rw [show env.load 1 0 8 = y.bb from lbb env he hb, mul_apply']
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [Nat.mul_comm]
    have lcnt : ∀ env : Env, env.mem0 = st.data.dmem →
        env.base 2 = y.bb + BitVec.ofNat 64 (4 * (t * w + j)) →
        env.load 2 0 4 = BitVec.ofNat 64 bc[t * w + j] := fun env he hb ↦
      load_eval (by rw [he, hb, BitVec.add_zero]; exact wcnt)
    have lgs : ∀ env : Env, env.mem0 = st.data.dmem → env.base 3 = y.gp + BitVec.ofNat 64 8 →
        env.load 3 8 8 = BitVec.ofNat 64 gpow.size := fun env he hb ↦
      load_eval (by rw [he, hb, BitVec.add_assoc, ← BitVec.ofNat_add]; exact wgs)
    have hcBad : ∀ env : Env, env.mem0 = st.data.dmem →
        env.base 2 = y.bb + BitVec.ofNat 64 (4 * (t * w + j)) → env.base 3 = y.gp + BitVec.ofNat 64 8 →
        cBad.eval env = decide (gpow.size ≤ bc[t * w + j]) := fun env he hb2 hb3 ↦ by
      simp only [cBad, SBool.eval, Sym.eval]
      rw [show env.load 3 8 8 = _ from lgs env he hb3, show env.load 2 0 4 = _ from lcnt env he hb2,
        ult_ofNat (by omega) (by omega)]
      simp only [CmpOp.apply, low_W64]
      by_cases hh : gpow.size < bc[t * w + j]
      · simp [hh, Nat.le_of_lt hh]
      · by_cases he' : gpow.size = bc[t * w + j]
        · simp [he']
        · have : ¬ gpow.size ≤ bc[t * w + j] := by omega
          simp only [hh, decide_false, Bool.false_or, this, beq_eq_false_iff_ne]
          intro hb
          have := congrArg BitVec.toNat hb
          simp only [BitVec.toNat_ofNat] at this
          omega
    have hreg_rb : (off y.tr 192 + BitVec.ofNat 64 8, 16) ∈ [(off y.tr 192 + BitVec.ofNat 64 8, 16)] :=
      List.mem_singleton_self _
    by_cases hcnt : bc[t * w + j] < gpow.size
    swap
    · -- `gpow`'s index out of bounds: the panic.
      let env := cenv m st.data [(off y.tr 192 + BitVec.ofNat 64 8, 16),
        (y.bb + BitVec.ofNat 64 (4 * (t * w + j)), 4), (y.gp + BitVec.ofNat 64 8, 16)] [1, 2, 3]
      have hwf : env.WFRo := by
        refine cenv_wf h.frame hC.nf ?_ fun r r' h1 hr _ _ _ _ he _ ↦ ?_
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨h.region hC mtr rfl (by decide) (by decide) rbl,
            h.region hC mbb rfl (by decide) (by omega) rcnt,
            h.region hC mgp rfl (by decide) (by decide) rgp⟩
        · exfalso
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          have := (List.getElem?_eq_some_iff.mp he).1
          simp only [List.length_cons, List.length_nil] at this
          omega
      have hm : Match env slotBadS st.data :=
        match_ofMachine_ro (ro := [1, 2, 3]) ⟨rfl, rfl, rfl, rfl, trivial⟩
          ⟨cenv_rsp h.rsp, cenv_ptr (r := 0) rfl (by
              show reg st.data .r15 = _
              rw [hS.r15, off, BitVec.add_assoc, BitVec.add_assoc]
              exact (BitVec.add_right_eq_self.mpr (by decide)).symm),
            cenv_ptr (r := 2) rfl (by
              show reg st.data .rdx = _
              rw [hS.rdx, BitVec.add_assoc]
              exact (BitVec.add_right_eq_self.mpr (by decide)).symm), trivial⟩ trivial trivial
          ⟨by
            show bcAddr.eval env = env.base 2 + BitVec.ofInt 64 0
            rw [hbcA env rfl (cenv_base (r := 0) rfl) rfl, cenv_base (r := 1) rfl]
            exact (BitVec.add_zero _).symm, trivial⟩
      have hc : cOut.eval env = false := by rw [hcOut env rfl]; simpa using hiB
      have hb : cBad.eval env = true := by
        rw [hcBad env rfl (cenv_base (r := 1) rfl) (cenv_base (r := 2) rfl)]; simpa using hcnt
      refine walk_then hp wSlotBad_eq hwf (by simp [AllOf, Stop.RetOk]) hpc hm
        ⟨fun _ ⟨_, hc1, _⟩ ↦ absurd (hc1.1.symm.trans hc) (by decide),
          fun st1 ⟨hm1, _, hpc1⟩ ↦ panic_leaf hp (by decide) hwf h.frame hC.nf wSlotBad_S01.2 hm1 hpc1
            fun _ h ↦ .inl h,
          fun _ ⟨_, hc1, _⟩ ↦ absurd (hc1.1.symm.trans hb) (by decide), trivial⟩
    -- The slot: written.
    have hi8 : 8 * (t * w + j) + 8 ≤ 8 * n := by omega
    have hcntL : bc[t * w + j] < gpow.toList.length := by simpa using hcnt
    have wg : WordAt st.data.dmem (y.gb + BitVec.ofNat 64 (8 * bc[t * w + j])) 8
        (cval gpow bc 0 (t * w + j)).toNat := by
      have hv : cval gpow bc 0 (t * w + j) = kWord gpow.toList[bc[t * w + j]] := by
        simp [cval, Array.getD, hiB, hcnt]
      rw [hv]
      exact h.word hC mgb (by omega) (KsAt.wordAt hks hcntL)
    have rg : Mapped m.dmem (y.gb + BitVec.ofNat 64 (8 * bc[t * w + j])) 8 :=
      (KsAt.wordAt hks hcntL).1
    have colJ : ∀ q, InRange y.base (8 * n) q → CountersJ y n gpow bc q :=
      fun q hq ↦ ⟨_, List.mem_cons_self, hq⟩
    have inCol : ∀ x < 8, InRange y.base (8 * n)
        (y.base + BitVec.ofNat 64 (8 * (t * w + j)) + BitVec.ofNat 64 x) := fun x hx ↦
      inRange_add (by omega) hn61
    have slotNW : NoWrap (y.base + BitVec.ofNat 64 (8 * (t * w + j))) 8 := noWrap_of_off hcnw rfl hi8
    have slotFr : Apart (stackBelow m 48) 56 (y.base + BitVec.ofNat 64 (8 * (t * w + j))) 8 :=
      apart_of_bytes hC.nf (by decide) (by decide) fun x hx hin ↦ hC.apart _ (colJ _ (inCol x hx)) hin
    have slotMap : Mapped st.data.dmem (y.base + BitVec.ofNat 64 (8 * (t * w + j))) 8 := fun x hx ↦ by
      rw [h.out _ (hC.apart _ (colJ _ (inCol x hx)))]
      split
      · rfl
      · have := hcol.1 (8 * (t * w + j) + x) (by omega)
        rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
    have apSlot : ∀ {a : BitVec 64} {N : Nat}, (a, N) ∈ countersReads y gpow bc → ∀ {b : BitVec 64} {o M : Nat},
        b = a + BitVec.ofNat 64 o → 0 < M → o + M ≤ N →
        Apart (y.base + BitVec.ofNat 64 (8 * (t * w + j))) 8 b M := fun {a N} ha {b o M} hb hM hoM ↦
      apart_of_bytes slotNW (by decide) hM fun x hx hin ↦ (inv_out hC.inv).2.2.1 _
        ⟨_, List.mem_singleton_self _, inRange_sub (N := 8 * n) rfl hi8 hin⟩
        ⟨_, ha, inRange_of_off hb (by omega)
          (by have := inv_readNoWrap hC.inv ha; unfold NoWrap at this; have := a.isLt; omega)⟩
    let env := cenv m st.data [(off y.tr 192 + BitVec.ofNat 64 8, 16),
      (y.bb + BitVec.ofNat 64 (4 * (t * w + j)), 4), (y.gp + BitVec.ofNat 64 8, 16),
      (y.gb + BitVec.ofNat 64 (8 * bc[t * w + j]), 8), (y.base + BitVec.ofNat 64 (8 * (t * w + j)), 8)]
      [1, 2, 3, 4]
    have hwf : env.WFRo := by
      refine cenv_wf h.frame hC.nf ?_ fun r r' h1 hr hne h1' e e' he he' ↦ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨h.region hC mtr rfl (by simp) (by simp) rbl,
          h.region hC mbb rfl (by simp) (by omega) rcnt,
          h.region hC mgp rfl (by simp) (by simp) rgp,
          h.region hC mgb rfl (by simp) (by omega) rg, slotMap, slotNW, slotFr⟩
      · have hl := (List.getElem?_eq_some_iff.mp he).1
        have hl' := (List.getElem?_eq_some_iff.mp he').1
        simp only [List.length_cons, List.length_nil] at hl hl'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        obtain rfl : r = 5 := by omega
        simp only [Nat.add_one_sub_one, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at he
        subst he
        rcases (by omega : r' = 1 ∨ r' = 2 ∨ r' = 3 ∨ r' = 4) with rfl | rfl | rfl | rfl <;>
          simp only [Nat.add_one_sub_one, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Nat.sub_self] at he' <;> subst he'
        · exact apSlot mtr rfl (by simp) (by simp)
        · exact apSlot mbb rfl (by simp) (by omega)
        · exact apSlot mgp rfl (by simp) (by simp)
        · exact apSlot mgb rfl (by simp) (by omega)
    have hb1 : env.base 1 = off y.tr 192 + BitVec.ofNat 64 8 := cenv_base (r := 0) rfl
    have hb2 : env.base 2 = y.bb + BitVec.ofNat 64 (4 * (t * w + j)) := cenv_base (r := 1) rfl
    have hb3 : env.base 3 = y.gp + BitVec.ofNat 64 8 := cenv_base (r := 2) rfl
    have hb4 : env.base 4 = y.gb + BitVec.ofNat 64 (8 * bc[t * w + j]) := cenv_base (r := 3) rfl
    have hb5 : env.base 5 = y.base + BitVec.ofNat 64 (8 * (t * w + j)) := cenv_base (r := 4) rfl
    have lgb : env.load 3 0 8 = y.gb := load_ptr (by rw [hb3, BitVec.add_zero]; exact wgb)
    have lg : (Sym.load 4 0 8).eval env = cval gpow bc 0 (t * w + j) :=
      load_ptr (by rw [hb4, BitVec.add_zero]; exact wg)
    have hm : Match env slotS st.data :=
      match_ofMachine_ro (ro := [1, 2, 3, 4]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
        ⟨cenv_rsp h.rsp, cenv_ptr (r := 0) rfl (by
            show reg st.data .r15 = _
            rw [hS.r15, off, BitVec.add_assoc, BitVec.add_assoc]
            exact (BitVec.add_right_eq_self.mpr (by decide)).symm),
          cenv_ptr (r := 2) rfl (by
            show reg st.data .rdx = _
            rw [hS.rdx, BitVec.add_assoc]
            exact (BitVec.add_right_eq_self.mpr (by decide)).symm), trivial⟩ trivial trivial
        ⟨by
          show bcAddr.eval env = env.base 2 + BitVec.ofInt 64 0
          rw [hbcA env rfl hb1 rfl, hb2]
          exact (BitVec.add_zero _).symm,
         by
          show gAddr.eval env = env.base 4 + BitVec.ofInt 64 0
          simp only [gAddr, Sym.eval]
          rw [lgb, show env.load 2 0 4 = _ from lcnt env rfl hb2, mul_apply', hb4,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.mul_comm]
          simp only [BinOp.apply, low_W64, ext_W64],
         by
          show slotAddr.eval env = env.base 5 + BitVec.ofInt 64 0
          simp only [slotAddr, Sym.eval]
          rw [show env.regs .r12 = reg st.data .r12 from rfl, show env.regs .r13 = reg st.data .r13 from rfl,
            hS.r12, hS.r13, hb5, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          simp only [BinOp.apply, low_W64, ext_W64]
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add], trivial⟩
    have hc : cOut.eval env = false := by rw [hcOut env rfl]; simpa using hiB
    have hb : cBad.eval env = false := by
      rw [hcBad env rfl hb2 hb3]; simpa using hcnt
    have hL8 : 8 * min w (n - t * w) ≤ 8 * n := by omega
    have hMore : cMore.eval env = !decide (j + 1 = min w (n - t * w)) := by
      simp only [cMore, SBool.eval, Sym.eval]
      rw [show env.regs .r8 = reg st.data .r8 from rfl, show env.regs .r13 = reg st.data .r13 from rfl,
        hS.r8, hS.r13, ProverX64V3Clmul.Pool.Fixups.eq64]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, ← BitVec.toNat_inj]
      simp only [BitVec.toNat_ofNat]
      omega
    have hLast : cLast.eval env = decide (t + 1 = c.stop) := by
      have hst64 : c.stop < 2 ^ 64 := by have := tasks_le (n := n) hw0; omega
      simp only [cLast, SBool.eval, Sym.eval]
      rw [show env.regs .rsi = reg st.data .rsi from rfl, show env.regs .rcx = reg st.data .rcx from rfl,
        h.rsi, h.rcx, ProverX64V3Clmul.Pool.Fixups.eq64]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, ← BitVec.toNat_inj]
      simp only [BitVec.toNat_ofNat]
      omega
    -- After a leaf that writes the slot: the words to `i + 1`, the frame, mapped memory.
    have hpost : ∀ {S' : SState} {st' : MachineData}, Match env S' st' → S'.mem = slotMem →
        Filled y gpow bc m (c.start * w) (t * w + j + 1) st'.dmem ∧
        (∀ j', 8 ≤ j' → j' < 56 → st'.dmem.get? (fr m j') = De.get? (fr m j')) ∧
        Kept m.dmem st'.dmem ∧ st'.df = m.df ∧ Mapped st'.dmem (stackBelow m 48) 56 := by
      intro S' st' hm' hmem
      have hg := get?_slot hm' hwf (b := y.base + BitVec.ofNat 64 (8 * (t * w + j))) rfl hmem
      refine ⟨filled_step h.out (by have := Nat.mul_le_mul_right w hcs; omega) hi hcnw fun q _ ↦ ?_,
        fun j' h1 h2 ↦ ?_, fun q hq ↦ hm'.kept_ro hwf _ (h.kept q hq), hm'.df.trans h.df,
        leaf_frame hm' hwf h.frame⟩
      · rw [hg, lg]
        rfl
      · have hn : ¬ InRange (y.base + BitVec.ofNat 64 (8 * (t * w + j))) 8 (fr m j') :=
          not_inRange_of_apart slotFr hC.nf slotNW
            (ProverAsm.Runtime.inRange_add_ofNat (stackBelow m 48) (by omega : j' < 56) (by decide))
        rw [hg, ite_eq_right (show ¬ ((fr m j' - (y.base + BitVec.ofNat 64 (8 * (t * w + j)))).toNat < 8) from hn)]
        exact h.hiF j' h1 h2
    have hkeep : ∀ {S' : SState} {st' : MachineData} {rs : List Reg64}, Match env S' st' →
        keepsAll S' rs = true → ∀ r ∈ rs, reg st' r = reg st.data r := fun hm' hk r hr ↦ reg_keep hm' hk hr
    refine walk_then hp wSlot_eq hwf (by simp [AllOf, Stop.RetOk]) hpc hm
      ⟨fun _ ⟨_, hc1, _⟩ ↦ absurd (hc1.1.symm.trans hc) (by decide),
        fun _ ⟨_, hc1, _⟩ ↦ absurd (hc1.1.symm.trans hb) (by decide),
        fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_,
        trivial⟩
    · -- The next slot.
      have hmore : j + 1 ≠ min w (n - t * w) := by
        have h1 : cMore.eval env = true := hc1.1
        rw [hMore] at h1; simpa using h1
      obtain ⟨hrsp2, hrdi2, hr132, hr152, hrdx2, hk2, hmem2⟩ := wSlot_S2
      obtain ⟨hF, hhi, hkp, hdf, hfr⟩ := hpost hm1 hmem2
      have hk := hkeep hm1 hk2
      refine slots hp hC hcs htc hstop (L' - 1) (j + 1) st1 (by omega) hpc1
        ⟨⟨leaf_rsp hm1 hrsp2, hfr, hhi, hF, by omega, hkp, hdf,
          (hk .rbx (by simp)).trans h.rbx, (hk .r14 (by simp)).trans h.r14,
          (hk .r11 (by simp)).trans h.r11, (hk .rcx (by simp)).trans h.rcx,
          (hk .rsi (by simp)).trans h.rsi, (hk .rbp (by simp)).trans h.rbp⟩, ?_,
          (hk .r12 (by simp)).trans hS.r12, ?_, (hk .r8 (by simp)).trans hS.r8,
          (hk .rax (by simp)).trans hS.rax, ?_, ?_⟩
      · refine (hm1.regs .rdi _ hrdi2).trans ?_
        show BinOp.apply .add .W64 (reg st.data .rdi) (BitVec.ofNat 64 1) = _
        rw [hrdi]
        simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
        rfl
      · refine (hm1.regs .r13 _ hr132).trans ?_
        show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .r13) = _
        rw [hS.r13]
        simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
        congr 1
        omega
      · refine (hm1.regs .r15 _ hr152).trans ?_
        show env.base 1 + BitVec.ofInt 64 (-200) = y.tr
        rw [hb1, off, BitVec.add_assoc, BitVec.add_assoc]
        exact BitVec.add_right_eq_self.mpr (by decide)
      · refine (hm1.regs .rdx _ hrdx2).trans ?_
        show env.base 3 + BitVec.ofInt 64 (-8) = y.gp
        rw [hb3, BitVec.add_assoc]
        exact BitVec.add_right_eq_self.mpr (by decide)
    · -- The claim's last slot: the `ret`.
      have h1 : cLast.eval env = true := hc1.1
      have h2 : cMore.eval env = false := hc1.2.1
      rw [hLast] at h1
      rw [hMore] at h2
      have hlast : t + 1 = c.stop := of_decide_eq_true h1
      have hend : j + 1 = min w (n - t * w) := by simpa using h2
      obtain ⟨hF, hhi, hkp, hdf, -⟩ := hpost hm1 wSlot_S3_mem
      have he : t * w + j + 1 = min (c.stop * w) n := by
        have : (t + 1) * w = t * w + w := by rw [Nat.add_mul, Nat.one_mul]
        rw [← hlast]; omega
      rw [he] at hF
      exact .done _ (.inr (.inl (ret_post hC h.hiF h.rbp wSlot_S3 hm1 hpc1 hF hhi hkp hdf)))
    · -- The task's last slot: the next task's head.
      have h1 : cLast.eval env = false := hc1.1
      have h2 : cMore.eval env = false := hc1.2.1
      rw [hLast] at h1
      rw [hMore] at h2
      have hlast : t + 1 ≠ c.stop := of_decide_eq_false h1
      have hend : j + 1 = min w (n - t * w) := by simpa using h2
      have hlt : t + 1 < c.stop := by omega
      have htw' : (t + 1) * w < n := mul_lt_of_lt_tasks hw0 (by omega)
      obtain ⟨hrsp4, hrbx4, hrsi4, hr144, hk4, hmem4⟩ := wSlot_S4
      obtain ⟨hF, hhi, hkp, hdf, hfr⟩ := hpost hm1 hmem4
      have hk := hkeep hm1 hk4
      have he : t * w + j + 1 = (t + 1) * w := by
        have : (t + 1) * w = t * w + w := by rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [he] at hF
      refine .done _ (.inr (.inr ⟨hpc1, hlt, leaf_rsp hm1 hrsp4, hfr, hhi, hF, by omega, hkp, hdf, ?_, ?_,
        (hk .r11 (by simp)).trans h.r11, (hk .rcx (by simp)).trans h.rcx, ?_,
        (hk .rbp (by simp)).trans h.rbp⟩))
      · refine (hm1.regs .rbx _ hrbx4).trans ?_
        show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .rbx) = _
        rw [h.rbx]
        simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
        congr 1
        omega
      · refine (hm1.regs .r14 _ hr144).trans ?_
        show BinOp.apply .sub .W64 (reg st.data .r14) (BitVec.ofNat 64 1) = _
        rw [h.r14]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [BitVec.ofNat_add, BitVec.neg_add, BitVec.sub_eq_add_neg]
      · refine (hm1.regs .rsi _ hrsi4).trans ?_
        show BinOp.apply .add .W64 (reg st.data .rsi) (BitVec.ofNat 64 1) = _
        rw [h.rsi]
        simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  termination_by L' => L'
  decreasing_by omega

end

end

end ProverAsm.Layout.Jobs.Counters
