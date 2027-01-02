module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Hint1
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Runtime.X64.CallRule
-- The walk's state at the stop, whose RDI the proof reads.
import all ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Walks
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Plan::new::{closure#0}` (x86-64): the ids' first block

- `heap_back`, `NumS.back`: at the return of the allocator, the task's state with the new blocks.
- `cap1_eval`, `go_hint1` (126): `malloc` of the ids' first block. `go_mal` (134): its failure stops the run.
- `P_store`: at an id's store; `win_id`: the id's place in the block. `id_leaf`: a leaf that writes there and in the frame. `ids_push`. `run_first` (136): the first id, the second iterator the first's copy.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint numberStep numberTask noMark listsPerTask)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverX64V3Clmul.Shim (emptyTableLabel emptyGroupLabel)
open ProverX64V3Clmul.Execute.ExecutePlanClosure0 (code jumpTargets)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next (gOf_lt inRange_sub word_agree nameIn_agree load_word load_wordAt' toNat_of_ofNat
  wordAt_of_bytes bytes_of_wordAt iterAt_agree word_write eval_not eval_cmpEq eval_isZero edgeOk2_within callOk2_within)

@[expose] public section

/-- At an id's store: ghost 51 its number, 46 its address. -/
def P_store [Host] (c : CC) (t r : Nat) : List Region → (Nat → BitVec 64) → MachineData → Prop :=
  P2 c t (fun g p names ids pr ↦ More c t g 51 p names ids pr ∧ ids.length < (g 44).toNat ∧ g 46 = g 43 + BitVec.ofNat 64 (4 * ids.length)) r

end

public section

section
variable [Host] {c : CC} {t : Nat}

/-- **The first capacity less one**: at least 3. -/
theorem cap1_eval {E : Env} {a b : Nat} (h52 : E.vars 52 = BitVec.ofNat 64 a) (h53 : E.vars 53 = BitVec.ofNat 64 b) (h : a + b < 2 ^ 33) :
    cap1T.eval E = BitVec.ofNat 64 (max (a + b) 3) := by
  have hs : loT.eval E = BitVec.ofNat 64 (a + b) := by
    show BinOp.apply .add .W64 (E.vars 52) (E.vars 53) = _
    rw [h52, h53, add64, ← BitVec.ofNat_add]
  have hc := ult_eval (E := E) (a := loT) (b := .lit 4) (y := 4) hs rfl (by omega) (by decide)
  show (if (SBool.cmp .ult .W64 loT (.lit 4)).eval E = true then BitVec.ofNat 64 3 else loT.eval E) = _
  rw [hc, hs]
  by_cases h4 : a + b < 4
  · rw [decide_eq_true h4, ite_eq_left rfl, show max (a + b) 3 = 3 by omega]
  · rw [decide_eq_false h4, ite_eq_right (by decide), show max (a + b) 3 = a + b by omega]

end

section
variable [Host] {c : CC} {k : Nat} {rt : Runtime} {tb : BitVec 64} {stop : MachineState → Prop} {cur : List Region} {g : Nat → BitVec 64}
  {st st' : MachineState} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {t : Nat}

/-- **After a call of the allocator** at `st'`, with the blocks `cs'` for it and `rest`: the task's state and the bytes of the frame above the return slot. -/
theorem heap_back (he : c.Entry) (hA : c.x.At k cur A P g st) (hk1 : Kept st.data.dmem st'.data.dmem) (hsp : rspOf st'.data = c.base)
    {hs : Nat → PartHdr} {own own' : List Region} (hC : Cm c cur g st'.data t hs own) {cs cs' rest : List Region} (hp : cur.Perm (cs ++ rest))
    {st2 : MachineState} (hb : CallBack (c.S + frameSize) c.S c.R c.W c.m0 rest (fun _ ↦ False) st' st2)
    (hoff : ∀ q, InWords cs' q → ¬ AllocRd (c.S + frameSize) c.R c.W c.m0 rest q) (hbl : BlocksIn st2.data.dmem cs')
    (h1 : cs'.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) (hpo : (cs' ++ rest).Perm (own' ++ prevBlocks hs c.start t))
    (hprev : ∀ q, InWords (prevBlocks hs c.start t) q → InWords rest q) {g' : Nat → BitVec 64} (hg : ∀ j < 39, g' j = g j) :
    Framed (c.S + frameSize) c.R c.W c.m0 rest c.S (fun _ ↦ False) st'.data st'.data.dmem cs' st2.data.dmem ∧
      Cm c (cs' ++ rest) g' st2.data t hs own' ∧
      (∀ i, 8 ≤ i → i < 328 → st2.data.dmem.get? (c.base + BitVec.ofNat 64 i) = st'.data.dmem.get? (c.base + BitVec.ofNat 64 i)) ∧
      ∀ q, InWords rest q → st2.data.dmem.get? q = st'.data.dmem.get? q := by
  obtain ⟨-, hsr⟩ := (CC.ok he).stack hsp (show 0 < frameSize by decide) fun q hq hmq ↦ hk1 _ (hA.mapped hq hmq)
  have hf : Framed (c.x.S + c.x.F) c.x.R c.x.W c.x.m0 rest c.x.S (fun _ ↦ False) st'.data st'.data.dmem cs' st2.data.dmem := hb.framed (fun _ h ↦ h) hoff
  obtain ⟨f1, f2, f3, f4, f5⟩ := (hC.held.perm hp).after (CC.ok he) hsp hsr (fun _ h ↦ h.elim) hf hbl h1
  exact ⟨hf, hC.called he hpo f1 hb.df (fun j hj ↦ hg j (by omega)) (hg _ (by decide)) (hg _ (by decide)) (hg _ (by decide)) f2 (fun q hq ↦ f3 q hq id)
    (fun q hq ↦ f5 q (hprev q hq)), fun i h8 hi ↦ f4 i h8 hi id, f5⟩

/-- The numbering's state after such a call. -/
theorem NumS.back (he : c.Entry) {hs hs' : Nat → PartHdr} {own own' : List Region} {o : Nat} {h : NumHeap} {names : List (String × Nat)} {pr : Bool} {p : IterPos}
    {d d' : MachineData} {cur' : List Region} {g' : Nat → BitVec 64} (hN : NumS c d.dmem o h names pr p) (hC : Cm c cur g d t hs (h.blocks ++ own))
    (hC' : Cm c cur' g' d' t hs' own') (ho : 15 ≤ o ∧ o + 72 ≤ 328)
    (h1 : ∀ i, 8 ≤ i → i < 328 → d'.dmem.get? (c.base + BitVec.ofNat 64 i) = d.dmem.get? (c.base + BitVec.ofNat 64 i))
    (h2 : ∀ q, InWords h.blocks q → d'.dmem.get? q = d.dmem.get? q) : NumS c d'.dmem o h names pr p :=
  hN.agree he (fun b hb ↦ (hC.held.own b (hC.perm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hb)))).2.1) (fun a n ha q hq ↦ by
      have h8 : 8 ≤ a ∧ a + n ≤ 328 := by
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ha
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      obtain ⟨i, hi, rfl⟩ := at_off hq
      rw [addr_add]
      exact h1 (a + i) (by omega) (by omega))
    (fun q hq ↦ (hC'.ro q (.inl hq)).trans (hC.ro q (.inl hq)).symm) h2

/-- **`malloc` of the ids' first block** (126 to 134). -/
theorem go_hint1 (he : c.Entry) (hbud : rt.budget ≤ c.S) (hp : Placed code k) {r n : Nat} (hA : c.x.At k cur hint1 (P_hint1 c t r cur) g st)
    (ih : ∀ cur' g' st2, c.x.At k cur' mal (P_mal c t r cur') g' st2 → GO rt tb stop c n cur' st2) : GO rt tb stop c (n + 1) cur st := by
  obtain ⟨hs, h, names, pr, p, hC, h29, hN, hrl, ⟨v, v1, v2⟩, hle⟩ := hA.at2.p
  have hr := (v2.inv he).1
  refine .runs (hA.walk hp wHint1 ⟨rfl, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ (.inr ?_), trivial⟩)
  have hw := callOk2_within ok_hint1
  have hk1 := hm.kept_ro hA.at2.wf
  have b0 := base0 (B := hint1) (more := []) rfl hC.bg k st.data
  have hC1 : Cm c cur g st'.data t hs (h.blocks ++ []) := hC.frame he hm.df hk1 (fun _ _ ↦ rfl) rfl rfl rfl fun q hq ↦
    frame_same hA (mA := []) rfl hC.bg hm hw (by decide) hq
  have hN1 := hN.leaf he hA rfl hC hm hw (by decide) (by decide)
  obtain ⟨r1, r2⟩ := call_hint1
  have hsp : rspOf st'.data = c.base := by
    refine (hm.regs .rsp _ r1).trans ?_
    show (hint1.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [b0]
    exact BitVec.add_zero _
  have hK := cap1_eval (E := hint1.envAt k g st.data) (a := (g 52).toNat) (b := (g 53).toNat) (by show g 52 = _; simp) (by show g 53 = _; simp) (by
    simp only [List.length_append, List.length_nil, List.length_singleton] at hr; omega)
  generalize hKe : max ((g 52).toNat + (g 53).toNat) 3 = K at hK
  have hKlt : K < 2 ^ 32 := by simp only [List.length_append, List.length_nil, List.length_singleton] at hr; omega
  have hB : (Sym.bin .add .W64 (.bin .mul .W64 cap1T (.lit 4)) (.lit 4)).eval (hint1.envAt k g st.data) = BitVec.ofNat 64 (4 * (K + 1)) := by
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (cap1T.eval (hint1.envAt k g st.data)) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 4) = _
    rw [hK]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, show K * 4 + 4 = 4 * (K + 1) by omega]
  have hdi : (reg st'.data .rdi).toNat = 4 * (K + 1) := toNat_of_ofNat ((hm.regs .rdi _ r2).trans hB) (by omega)
  have hgg : ∀ (d : MachineData), (∀ j < 39, gC σMal [(.rax, 39)] [] (hint1.envAt k g st.data) d j = g j) ∧
      gC σMal [(.rax, 39)] [] (hint1.envAt k g st.data) d 39 = reg d .rax ∧ gC σMal [(.rax, 39)] [] (hint1.envAt k g st.data) d 40 = BitVec.ofNat 64 K := fun d ↦
    ⟨fun j hj ↦ by
      have h : List.find? (fun q : Reg64 × Nat ↦ q.2 == j) [(.rax, 39)] = none := by
        rw [List.find?_eq_none]
        intro q hq
        obtain rfl := List.mem_singleton.mp hq
        simp only [beq_iff_eq]
        omega
      have h2 : gC σMal [(.rax, 39)] [] (hint1.envAt k g st.data) d j = gOf σMal (hint1.envAt k g st.data) j := by
        unfold gC
        rw [h]
        rfl
      rw [h2]
      exact gOf_lt (m := 40) (by decide) (by omega) _, rfl, hK⟩
  refine go_call (.malloc (hA.heap (CC.ok he) (show 0 < frameSize by decide) hbud hk1 hsp (by call_rule hC1.df)) hpc.1 (by omega) fun st2 bs' hb hres ↦ ?_)
  obtain ⟨g1, g2, g3⟩ := hgg st2.data
  have hcause : reg st2.data .rax = 0#64 → Host.refuses := fun h0 ↦ by
    rcases hres with ⟨-, -, hr'⟩ | ⟨hnew, -, -⟩
    · exact hr'
    · exact absurd h0 hnew.ne
  have fin : ∀ cs', bs' = cs' ++ cur → (∀ q, InWords cs' q → ¬ AllocRd (c.S + frameSize) c.R c.W c.m0 cur q) → BlocksIn st2.data.dmem cs' →
      (cs'.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) → cs' = (if reg st2.data .rax = 0#64 then [] else idsBlk (reg st2.data .rax) (K + 1)) →
      GO rt tb stop c n bs' st2 := fun cs' e hoff hbl hpw hcs ↦ by
    subst e
    obtain ⟨hf, hC2, h1, h2⟩ := heap_back (cs := []) (own' := h.blocks ++ cs') he hA hk1 hsp hC1 (.refl _) hb hoff hbl hpw (by
      have h1 : cur.Perm (h.blocks ++ prevBlocks hs c.start t) := by have := hC1.perm; rwa [List.append_nil] at this
      refine (List.Perm.append_left cs' h1).trans ?_
      rw [← List.append_assoc]
      exact List.perm_append_comm.append_right _) (fun q hq ↦ (InWords.right hq).perm hC1.perm.symm) g1
    have hN2 := hN1.back he hC1 hC2 (by omega) h1 fun q hq ↦ h2 q ((InWords.left (InWords.left hq)).perm hC1.perm.symm)
    refine ih _ _ st2 (hA.call (cur := cur) (CC.ok he) hm rfl ok_hint1 (hb.pc.trans hpc.2) hsp hb.rsp hb.regs hf (fun _ h ↦ h.elim) rfl hC.bg.base rfl
      (show ∀ r < 6, r ∈ mal.ro ↔ r ∈ baseRo by decide) hC2.bg.base (fun q hq ↦ by cases hq)
      (fun q hq ↦ align_ok he (base_at (B := mal) (more := []) rfl hC2.bg k _ (r := 0) (by decide) rfl) q hq)
      ⟨hs, h, names, pr, p, ?_, (g1 _ (by decide)).trans h29, hN2, hrl, ⟨v, (congrArg (BitVec.setWidth 32) (g1 35 (by decide))).trans v1, v2⟩, ?_, ?_⟩)
    · rw [hcs] at hC2 ⊢
      show Cm c _ _ _ t hs (h.blocks ++ if gC σMal [(.rax, 39)] [] (hint1.envAt k g st.data) st2.data 39 = 0#64 then [] else
        idsBlk (gC σMal [(.rax, 39)] [] (hint1.envAt k g st.data) st2.data 39) (cap1 (gC σMal [(.rax, 39)] [] (hint1.envAt k g st.data) st2.data)))
      rw [g2, show cap1 (gC σMal [(.rax, 39)] [] (hint1.envAt k g st.data) st2.data) = K + 1 by unfold cap1; rw [g3, toNat_of_ofNat rfl (by omega)]]
      exact hC2
    · unfold cap1
      rw [g3, toNat_of_ofNat rfl (by omega)]
      omega
    · intro h0
      rw [g2] at h0
      exact hcause h0
  rcases hres with ⟨h0, rfl, hr'⟩ | ⟨hnew, -, rfl⟩
  · exact fin [] rfl (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil (ite_eq_left h0).symm
  · rw [hdi] at hnew
    refine fin [(reg st2.data .rax, 4 * (K + 1))] (by rw [hdi]; rfl) (fun q ⟨b, hb, hq⟩ ↦ ?_) (fun b hb ↦ ?_) (List.pairwise_singleton _ _) (ite_eq_right hnew.ne).symm
    · obtain rfl := List.mem_singleton.mp hb
      exact hnew.off q hq
    · obtain rfl := List.mem_singleton.mp hb
      exact ⟨hnew.ne, hnew.pos, hnew.mapped, hnew.noWrap, hnew.top⟩

/-- **A `u32` of the ids' block** as a window. -/
theorem win_id (he : c.Entry) {hs : Nat → PartHdr} {h : NumHeap} {ptr : BitVec 64} {cap i : Nat} {d : MachineData} (hC : Cm c cur g d t hs (h.blocks ++ idsBlk ptr cap))
    (hi : i < cap) {B : Cut2} {r : Nat} (hr : r ∈ B.born) : c.x.Win cur B r (ptr + BitVec.ofNat 64 (4 * i)) 4 ∧
      Mapped d.dmem (ptr + BitVec.ofNat 64 (4 * i)) 4 ∧ NoWrap (ptr + BitVec.ofNat 64 (4 * i)) 4 ∧
      ∀ j < 4, ¬ InRange c.base (frameSize + 8) (ptr + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) := by
  have hm : (ptr, 4 * cap) ∈ cur := hC.perm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  obtain ⟨h1, h2, h3⟩ := hC.held.own _ hm
  have h2' := h2
  unfold NoWrap at h2'
  simp only at h2'
  have ht : (ptr + BitVec.ofNat 64 (4 * i)).toNat = ptr.toNat + 4 * i := toNat_add_ofNat _ _ (by omega)
  have hw : Fun.Within (ptr + BitVec.ofNat 64 (4 * i)) 4 (ptr, 4 * cap) := ⟨by rw [ht]; exact Nat.le_add_right _ _, by rw [ht]; simp only; omega⟩
  refine ⟨.inr ⟨hr, _, hm, hw⟩, Next.Within.mapped hw h1, Next.Within.noWrap hw h2, fun j hj hf ↦ ?_⟩
  obtain ⟨a, ha, e⟩ := at_off hf
  exact h3 _ (e ▸ hw.byte hj) (.inr (.inr (.inl (frame_scr (x := c.x) he.fn ha))))

omit [Host] in
/-- **A number stored**: the ids with one more. -/
theorem ids_push {d d' : DataMem} {ptr : BitVec 64} {cap : Nat} {ids : List Nat} (h : IdsAt d ptr cap ids) (hlt : ids.length < cap)
    (hnw : NoWrap ptr (4 * cap)) {v : Nat} (hw : WordAt d' (ptr + BitVec.ofNat 64 (4 * ids.length)) 4 v)
    (hd : ∀ q, InRange ptr (4 * cap) q → ¬ InRange (ptr + BitVec.ofNat 64 (4 * ids.length)) 4 q → d'.get? q = d.get? q) :
    IdsAt d' ptr cap (ids ++ [v]) := by
  have hl : (ids ++ [v]).length = ids.length + 1 := by rw [List.length_append, List.length_singleton]
  unfold NoWrap at hnw
  refine ⟨by omega, h.pos, h.small, fun i hi ↦ ?_⟩
  by_cases hiv : i < ids.length
  · rw [List.getElem_append_left hiv]
    refine word_agree (h.vals i hiv) fun q hq ↦ hd q (inRange_sub hq (by omega) (by omega)) fun h' ↦ ?_
    have := Next.off_meet (N := 4 * cap) hq h' (by omega) (by omega) (by omega)
    omega
  · obtain rfl : i = ids.length := by omega
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa using hw

/-- **A leaf that writes in the frame and the number `i`'s place** (region 6): what it leaves. -/
theorem id_leaf (he : c.Entry) {gh : Nat} (hA : c.x.At k cur A P g st) (hrs : A.rs = baseRs ++ [(gh, 4)]) {hs : Nat → PartHdr} {h : NumHeap}
    {ptr : BitVec 64} {cap i : Nat} (hC : Cm c cur g st.data t hs (h.blocks ++ idsBlk ptr cap)) (hi : i < cap)
    (hgh : g gh = ptr + BitVec.ofNat 64 (4 * i)) {S : SState} {m' : MachineData} (hm : Match (A.envAt k g st.data) S m') {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hl : ∀ l ∈ lim, l.1 = 0 ∧ l.2.2 ≤ 328 ∨ l.1 = 6 ∧ l.2.2 ≤ 4) :
    (∀ q, ¬ InRange c.base (frameSize + 8) q → ¬ InRange (ptr + BitVec.ofNat 64 (4 * i)) 4 q → m'.dmem.get? q = st.data.dmem.get? q) ∧
      (∀ g' : Nat → BitVec 64, (∀ j < 35, g' j = g j) → Cm c cur g' m' t hs (h.blocks ++ idsBlk ptr cap)) ∧
      (∀ q, c.R q ∨ InWords h.blocks q → m'.dmem.get? q = st.data.dmem.get? q) ∧
      ∀ a n, a + n ≤ 328 → (∀ l ∈ lim, l.1 = 0 → l.2.2 ≤ a ∨ a + n ≤ l.2.1) → ∀ q, InRange (c.base + BitVec.ofNat 64 a) n q →
        m'.dmem.get? q = st.data.dmem.get? q := by
  have hr6 := win_at hrs g k st.data 0 rfl
  have hb0 := base_at hrs hC.bg k st.data (r := 0) (by decide) rfl
  obtain ⟨-, -, -, hoff4⟩ := win_id he hC hi (B := store) (r := 6) (by decide)
  rw [hgh] at hr6
  have hmi : (ptr, 4 * cap) ∈ cur := hC.perm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  obtain ⟨-, hnwi, howi⟩ := hC.held.own _ hmi
  unfold NoWrap at hnwi
  simp only at hnwi
  have hd : ∀ q, ¬ InRange c.base (frameSize + 8) q → ¬ InRange (ptr + BitVec.ofNat 64 (4 * i)) 4 q → m'.dmem.get? q = st.data.dmem.get? q :=
    fun q h1 h2 ↦ hm.sameOutside_within hA.at2.wf hw q fun ⟨l, h, b, sz, hb, h3, h4⟩ ↦ by
      rcases hl l h with ⟨e, h5⟩ | ⟨e, h5⟩
      · rw [e] at hb
        cases hb0.symm.trans hb
        obtain ⟨i, hi, rfl⟩ := addr_of_range (b := c.base) (n := frameSize + 8) (Nat.le_trans (Nat.le_add_right _ _) h3)
          (Nat.lt_of_lt_of_le h4 (Nat.add_le_add_left h5 _))
        exact h1 (inRange_base_add hi)
      · rw [e] at hb
        cases hr6.symm.trans hb
        obtain ⟨i, hi, rfl⟩ := addr_of_range (n := 4) (Nat.le_trans (Nat.le_add_right _ _) h3) (Nat.lt_of_lt_of_le h4 (Nat.add_le_add_left h5 _))
        exact h2 (inRange_base_add hi)
  have hblk : ∀ {q}, InRange (ptr + BitVec.ofNat 64 (4 * i)) 4 q → InWords (idsBlk ptr cap) q := fun hq ↦
    ⟨_, List.mem_singleton_self _, inRange_sub (N := 4 * cap) hq (by omega) (by omega)⟩
  have hsep : ∀ {q}, InWords (h.blocks ++ prevBlocks hs c.start t) q → ¬ InRange (ptr + BitVec.ofNat 64 (4 * i)) 4 q := fun {q} hq hq' ↦ by
    have hpp : cur.Perm (idsBlk ptr cap ++ (h.blocks ++ prevBlocks hs c.start t)) := hC.perm.trans (by
      rw [← List.append_assoc]; exact List.perm_append_comm.append_right _)
    exact (hC.held.perm hpp).sep (hblk hq') hq
  have hsepO : ∀ {q}, c.x.Own q → ¬ InRange (ptr + BitVec.ofNat 64 (4 * i)) 4 q := fun ho hq ↦ by
    obtain ⟨b, hb, hq'⟩ := hblk hq
    obtain rfl := List.mem_singleton.mp hb
    exact howi _ hq' ho
  have hR : ∀ q, c.R q ∨ HeapGot q → m'.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hd q (off_frame he hC.held (.inl hq)) (hsepO ((CC.ok he).rd hq).1)
  refine ⟨hd, fun g' hg ↦ hC.agree he (hm.df.trans hC.df) (hm.kept_ro hA.at2.wf) (fun j hj ↦ hg j (by omega)) (hg _ (by decide)) (hg _ (by decide))
      (hg _ (by decide)) hR (fun t' a b q hq ↦ hd q (off_frame he hC.held (.inr (.inl ((slot_num he a (Nat.lt_trans b hC.hi)).2.2 q hq))))
        (hsepO (.inr (.inl ((slot_num he a (Nat.lt_trans b hC.hi)).2.2 q hq)))))
      fun q hq ↦ hd q (off_frame he hC.held (.inr (.inr ((InWords.right hq).perm hC.perm.symm)))) (hsep hq.right),
    fun q hq ↦ hq.elim (fun h ↦ hR q (.inl h)) fun hq ↦ hd q (off_frame he hC.held (.inr (.inr ((InWords.left (InWords.left hq)).perm hC.perm.symm))))
      (hsep hq.left), fun a n h1 h2 q hq ↦ frame_obj he hA hrs hC.bg hm hw h1 (fun l h ↦ ?_) hq⟩
  rcases hl l h with ⟨e, h5⟩ | ⟨e, h5⟩
  · exact .inl ⟨e, h2 l h e⟩
  · exact .inr ⟨_, 4, by rw [e]; exact hr6, h5, hoff4⟩

/-- **The first number** (136 to 164): the iterator copied to 200. -/
theorem run_first (he : c.Entry) (hp : Placed code k) {r : Nat} (hA : c.x.At k cur first (P_first c t r cur) g st) :
    Eventually (c.x.tr rt cur) (fun st' ↦ ∃ g', c.x.At k cur loop (P_loop c t r cur) g' st') st := by
  obtain ⟨hs, h, names, pr, p, hC, h29, hN, hrl, ⟨v, v1, v2⟩, hcap⟩ := hA.at2.p
  refine hA.walk hp wFirst ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨gOf σFirst (first.envAt k g st.data), ?_⟩, trivial⟩
  have hw := edgeOk2_within ok_first
  have hk1 := hm.kept_ro hA.at2.wf
  have hC := hC
  replace hC : Cm c cur g st.data t hs (h.blocks ++ idsBlk (g 39) (cap1 g)) := hC
  have hvl : v < 2 ^ 32 := v2.val he v (by simp)
  have hr6 := win_at (B := first) (more := [(39, 4)]) rfl g k st.data 0 rfl
  have hb0 := base_at (B := first) (more := [(39, 4)]) rfl hC.bg k st.data (r := 0) (by decide) rfl
  have b0 := Env.base_eq hb0
  have hmi : (g 39, 4 * cap1 g) ∈ cur := hC.perm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hnwi := (hC.held.own _ hmi).2.1
  have z39 : g 39 + BitVec.ofNat 64 (4 * 0) = g 39 := BitVec.add_zero _
  obtain ⟨hd1, hCm, hrh, hfo⟩ := id_leaf he hA (gh := 39) rfl hC (i := 0) (by unfold cap1; omega) z39.symm hm hw (by decide)
  rw [z39] at hd1
  have hσ : ∀ j < 43, gOf σFirst (first.envAt k g st.data) j = g j := fun j hj ↦ gOf_lt (m := 43) (by decide) hj _
  have e43 : gOf σFirst (first.envAt k g st.data) 43 = g 39 := by
    show (first.envAt k g st.data).base 6 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hr6]
    exact BitVec.add_zero _
  have e44 : (gOf σFirst (first.envAt k g st.data) 44).toNat = cap1 g := by
    show (BinOp.apply .add .W64 (g 40) (BitVec.ofNat 64 1)).toNat = _
    rw [add64]
    unfold cap1 at hcap ⊢
    exact toNat_add_ofNat _ _ (by omega)
  have hC2 := hCm (gOf σFirst (first.envAt k g st.data)) fun j hj ↦ hσ j (by omega)
  -- the iterator's words
  have fo : ∀ {a n : Nat}, 8 ≤ a → (a + n ≤ 16 ∨ 32 ≤ a) → a + n ≤ 200 → ∀ q, InRange (c.base + BitVec.ofNat 64 a) n q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun {a n} h1 h2 h3 ↦ hfo a n (by omega) fun l hl e ↦ by
    simp only [limF, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact .inl (by simp only; omega)
    · simp only; omega
    · exact .inr (by simp only; omega)
    · exact absurd e (by decide)
  have hcopy : ∀ i, i < 9 → ∀ x, WordAt st.data.dmem (c.base + BitVec.ofNat 64 96 + BitVec.ofNat 64 (8 * i)) 8 x →
      WordAt st'.data.dmem (c.base + BitVec.ofNat 64 200 + BitVec.ofNat 64 (8 * i)) 8 x := fun i hi x hx ↦ by
    have hl : (Sym.load 0 (96 + 8 * i) 8).eval (first.envAt k g st.data) = BitVec.ofNat 64 x := load_word (by
      rw [b0, ← addr_add c.base 96 (8 * i)]; exact hx)
    have := words_at hm hb0 mem_first.1 (i := i) (by simpa using hi) (by omega) (x := BitVec.ofNat 64 x) (by
      rw [List.getElem_map, List.getElem_range]; exact hl)
    rw [addr_add]
    rwa [toNat_of_ofNat rfl (Nat.lt_of_lt_of_le (Next.word_lt hx) (by decide))] at this
  have hit : IterAt st'.data.dmem (c.base + BitVec.ofNat 64 200) (hdr c) c.e c.ls c.hp p := by
    obtain ⟨-, w0, w8, w16, w24, w32, i1, i2, hf, w56⟩ := hN.iter
    refine ⟨frame_mapped he hA hk1 (by omega), ?_, hcopy 1 (by decide) _ w8, hcopy 2 (by decide) _ w16, hcopy 3 (by decide) _ w24,
      hcopy 4 (by decide) _ w32, i1, i2, ?_, hcopy 7 (by decide) _ w56⟩
    · have := hcopy 0 (by decide) _ (by rw [BitVec.add_zero]; exact w0)
      rwa [BitVec.add_zero] at this
    · obtain ⟨i, hi, front⟩ := p
      cases front with
      | none => exact hcopy 5 (by decide) _ hf
      | some j => exact ⟨hf.1, hf.2.1, hcopy 5 (by decide) _ hf.2.2.1, hcopy 6 (by decide) _ hf.2.2.2⟩
  have hNb : ∀ b ∈ h.blocks, NoWrap b.1 b.2 := fun b hb ↦
    (hC.held.own b (hC.perm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hb)))).2.1
  have hN2 : NumS c st'.data.dmem 200 h names pr p := ⟨numAt_agree hN.num hNb (fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact fo (a := 168) (n := 32) (by omega) (by omega) (by omega) q hq
      · exact fo (a := 48) (n := 24) (by omega) (by omega) (by omega) q hq
      · exact fo (a := 15) (n := 1) (by omega) (by omega) (by omega) q hq)
    (fun q hq ↦ hrh q (.inl (he.names q hq))) (fun q hq ↦ hrh q (.inr hq))
    (fun h0 q hq ↦ by
      exact hrh q (.inl ((he.constsR (grpAddr, 16) (by simp [planConstRegions])).2 q (hN.empty h0 ▸ hq)))), hN.empty, hit⟩
  have hid : WordAt st'.data.dmem (g 39 + BitVec.ofNat 64 (4 * 0)) 4 v := by
    refine word_write hm hr6 (o := 0) (by decide) mem_first.2 ?_ hvl
    show (UnOp.apply .trunc .W32 (g 35)).toNat = v
    simp only [UnOp.apply, toNat_ext, toNat_low, Width.bits]
    have := congrArg BitVec.toNat v1
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvl] at this
    rw [this]
  have hids : IdsAt st'.data.dmem (g 39) (cap1 g) [v] := ids_push (d := st.data.dmem) (ids := []) ⟨Nat.zero_le _, by unfold cap1; omega,
      by unfold cap1 at hcap ⊢; omega, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩ (by unfold cap1; exact Nat.succ_pos _) hnwi hid fun q hq hq' ↦
    hd1 q (off_frame he hC.held (.inr (.inr ⟨_, hmi, hq⟩))) (by rwa [show g 39 + BitVec.ofNat 64 (4 * ([] : List Nat).length) = g 39 from BitVec.add_zero _] at hq')
  exact step0 (B := loop) he rfl (by decide) rfl rfl hA hm hpc ok_first hC2.bg hC2.held.own ⟨hs, h, names, pr, p, [v], by rw [e43, e44]; exact hC2,
    (hσ _ (by decide)).trans h29, hN2, hrl, by rw [e43, e44]; exact hids, rfl, v2⟩

/-- **At an id's store.** -/
theorem at_store (he : c.Entry) (hA : c.x.At k cur A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + store.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A store 6 S lim = true) {r : Nat}
    (hP : P_store c t r cur (gOf σ (A.envAt k g st.data)) st'.data) : c.x.At k cur store (P_store c t r cur) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hs, h, names, pr, p, ids, hC, h29, hN, hrl, hI, h45, hM, hlt, h46⟩ := id hP
  obtain ⟨w1, w2, w3, -⟩ := win_id he hC hlt (B := store) (r := 6) (by decide)
  refine step1 (B := store) (gh := 46) (n := 4) he rfl (by decide) rfl hA hm hpc hok hC.bg hC.held.own (by decide) (h46 ▸ w1) (h46 ▸ w2) (h46 ▸ w3)
    (fun q hq ↦ ?_) hP
  have b6 := Env.base_eq (win_at (B := store) (more := [(46, 4)]) rfl (gOf σ (A.envAt k g st.data)) k st'.data 0 rfl)
  simp only [store, bodyCut, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [b6]; exact (BitVec.add_zero _).symm
  · rw [b6, h46]
    refine Eq.trans ?_ (BitVec.add_zero _).symm
    show BinOp.apply .add .W64 (gOf σ (A.envAt k g st.data) 43) (BinOp.apply .mul .W64 (gOf σ (A.envAt k g st.data) 45) (BitVec.ofNat 64 4)) = _
    rw [h45, add64]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- **After the first `malloc`** (134): its failure stops the run, with RDI `4`. -/
theorem go_mal (he : c.Entry) (hp : Placed code k) (hstp : ∀ st, Runtime.AllocAbort st → stop st) {r n : Nat}
    (hA : c.x.At k cur mal (P_mal c t r cur) g st) (ih : ∀ g' st2, c.x.At k cur first (P_first c t r cur) g' st2 → GO rt tb stop c n cur st2) :
    GO rt tb stop c n cur st := by
  obtain ⟨hs, h, names, pr, p, hC, h29, hN, hrl, hv, hcap, hcz⟩ := hA.at2.p
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 39) (.var 39)) (.lit 0)).eval (mal.envAt k g st.data) = decide (g 39 = 0#64) := eval_isZero
  refine .runs (hA.walk hp wMal ⟨rfl, trivial, trivial⟩ ⟨fun st' ⟨hm, hc0, hpc⟩ ↦ .done _ (.inl (hstp _ (.of_raw hpc.1 (by
      rw [show reg st'.data .rdi = _ from hm.regs .rdi (.lit 4) (by decide +kernel)]
      exact (by decide : (4#64 : BitVec 64) ≠ 0)) (hcz (of_decide_eq_true (hz.symm.trans hc0.1)))))),
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (ih (gOf [] (mal.envAt k g st.data)) st' ?_)), trivial⟩)
  have h0 := of_decide_eq_false (hz.symm.trans hc.1)
  have hw := edgeOk2_within ok_mal
  have hC' : Cm c cur g st'.data t hs (h.blocks ++ idsBlk (g 39) (cap1 g)) := by
    have := hC.frame he (g' := g) hm.df (hm.kept_ro hA.at2.wf) (fun _ _ ↦ rfl) rfl rfl rfl fun q hq ↦
      frame_same hA (mA := []) rfl hC.bg hm hw (by decide) hq
    simpa only [h0, ↓reduceIte] using this
  have hN' := hN.leaf he hA rfl hC hm hw (by decide) (by decide)
  obtain ⟨w1, w2, w3, -⟩ := win_id he hC' (i := 0) (by unfold cap1; omega) (B := first) (r := 6) (by decide)
  rw [show g 39 + BitVec.ofNat 64 (4 * 0) = g 39 from BitVec.add_zero _] at w1 w2 w3
  exact step1 (B := first) (gh := 39) (n := 4) he rfl (by decide) rfl hA hm hpc ok_mal hC'.bg hC'.held.own (by decide) w1 w2 w3 (fun q hq ↦ by cases hq)
    ⟨hs, h, names, pr, p, hC', h29, hN', hrl, hv, hcap⟩

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
