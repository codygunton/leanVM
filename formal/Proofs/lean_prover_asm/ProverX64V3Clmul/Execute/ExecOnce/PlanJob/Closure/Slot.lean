module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Grow
import ProverAsm.Heavy

/-!
# `Plan::new::{closure#0}` (x86-64): the task's end, the part in its slot

- `P_slot`, `run_freed` (100 to 105). `slot_done`: what the slot's writes leave, the part of the task done.
- `go_slot` (105): the next task, or the return.
- `win_slot`, `slot_apart`: the slots. `post_agree`, `go_ret`: the end of the walk.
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

/-- Before the slot's writes. -/
def P_slot [Kraken.Labels] (c : CC) (t : Nat) (cur : List Region) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ hs hn ih, Cm c cur g d t hs (hn.block 24 ++ ih.block 4) ∧ g 29 = c.e.slots ∧ EndF c g d.dmem t hn ih ∧ g 48 = c.e.slot t ∧
    g 36 = BitVec.ofNat 64 (numberTask (taskHints c.ls t)).1.length

/-- **The tasks before `t` done**: the blocks are their parts'. -/
structure Dn [Kraken.Labels] (c : CC) (cur : List Region) (d : MachineData) (t : Nat) (hs : Nat → PartHdr) : Prop where
  df : d.df = false
  perm : cur.Perm (prevBlocks hs c.start t)
  held : c.x.Held cur d.dmem
  ro : ∀ q, c.R q ∨ HeapGot q → d.dmem.get? q = c.m0.dmem.get? q
  parts : ∀ t', c.start ≤ t' → t' < t → PartIn c.N d.dmem (c.e.slot t') (hs t') (numberTask (taskHints c.ls t'))

end

public section

section
variable [Kraken.Labels] {c : CC} {cur : List Region} {g : Nat → BitVec 64} {t : Nat}

theorem slot_eval {E : Env} (h29 : E.vars 29 = c.e.slots) (h33 : E.vars 33 = BitVec.ofNat 64 t) : slotS.eval E = c.e.slot t := by
  show BinOp.apply .add .W64 (E.vars 29) (BinOp.apply .mul .W64 (E.vars 33) (BitVec.ofNat 64 56)) = _
  rw [h29, h33, add64]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_mul, Nat.mul_comm]
  rfl

/-- `stop` is a word. -/
theorem stop_lt (he : c.Entry) : c.stop < 2 ^ 64 := by
  have h1 := he.tasks
  obtain ⟨-, h3, -⟩ := he.lists
  have h4 : c.e.tasks = (c.e.n + 1024 - 1) / 1024 := rfl
  unfold NoWrap at h3
  omega

/-- **The base regions past the frame** are bytes that the closure reads. -/
theorem base_rd (he : c.Entry) {j : Nat} (hj : 0 < j) {b : BitVec 64} {n : Nat} (hb : (baseList c)[j]? = some (b, n)) {i : Nat} (hi : i < n) :
    c.R (b + BitVec.ofNat 64 i) ∨ HeapGot (b + BitVec.ofNat 64 i) := by
  have got : ∀ l ∈ runtimeSyms, l ≠ "__tls_get_addr" → i < 8 → HeapGot (gotAddr l + BitVec.ofNat 64 i) := fun l hl hne h ↦
    ⟨l, hl, hne, inRange_base_add h⟩
  match j, hb with
  | 0, _ => exact absurd hj (by decide)
  | 1, hb => cases hb; exact .inl ((he.words (c.e.env, c.e.cap.toNat) (by simp [PlanEnv.words])).2.2 i hi)
  | 2, hb => cases hb; exact .inl ((const_rd he (b := (tblAddr, 32)) (by simp [planConstRegions])).2 i hi)
  | 3, hb => cases hb; exact .inr (got "malloc" (by simp [runtimeSyms]) (by decide) hi)
  | 4, hb => cases hb; exact .inr (got "realloc" (by simp [runtimeSyms]) (by decide) hi)
  | 5, hb => cases hb; exact .inr (got "free" (by simp [runtimeSyms]) (by decide) hi)
  | _ + 6, hb => simp [baseList] at hb

/-- **The slot as a window.** -/
theorem win_slot (he : c.Entry) (h1 : c.start ≤ t) (h2 : t < c.stop) {B : Cut2} {r : Nat} (hbo : r ∉ B.born) :
    c.x.Win cur B r (c.e.slot t) 56 := by
  obtain ⟨hnw, -, hW⟩ := slot_num he h1 h2
  have hWi : ∀ i < 56, c.W (c.e.slot t + BitVec.ofNat 64 i) := fun i hi ↦ hW _ (inRange_base_add hi)
  refine .inl ⟨clean_own (x := c.x) he.fn hnw fun q hq ↦ .inr (hW q hq), hbo, fun _ ↦ hWi, fun j b' n' hb _ ↦ ?_⟩
  obtain ⟨-, hn'⟩ := base_clean he j b' n' hb
  refine Classical.byContradiction fun hap ↦ ?_
  obtain ⟨a, ⟨h3, h4⟩, h5, h6⟩ := common_of_not_apart (show 0 < 56 by decide) hn' hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h3 h4
  obtain ⟨i', hi', e⟩ := addr_of_range h5 h6
  have hw := hWi i hi
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · cases hb
    exact (he.fn.own _ (.inr hw)).2 (e ▸ frame_scr (x := c.x) he.fn hi')
  · exact ((CC.ok he).rd (base_rd he h0 hb hi')).2.1 (e ▸ hw)

/-- Two slots have no common byte. -/
theorem slot_apart (he : c.Entry) {t' : Nat} (h1 : c.start ≤ t) (h2 : t < c.stop) (h1' : c.start ≤ t') (h2' : t' < c.stop) (hne : t' ≠ t) {q : BitVec 64}
    (hq : InRange (c.e.slot t) 56 q) : ¬ InRange (c.e.slot t') 56 q := fun hq' ↦ by
  obtain ⟨n1, e1, -⟩ := slot_num he h1 h2
  obtain ⟨n2, e2, -⟩ := slot_num he h1' h2'
  unfold NoWrap at n1 n2
  rw [inRange_iff n1] at hq
  rw [inRange_iff n2] at hq'
  omega

/-- **At the return**: the claim's postcondition. -/
theorem Dn.post {d : MachineData} {hs : Nat → PartHdr} (h : Dn c cur d t hs) (ht : c.stop ≤ t)
    (hts : prevBlocks hs c.start t = prevBlocks hs c.start c.stop) : ClosPost c.toClosArgs c.m0 cur d :=
  ⟨h.df, hs, hts ▸ h.perm, h.held.blocksIn, h.held.apart, fun t' a b ↦ h.parts t' a (Nat.lt_of_lt_of_le b ht)⟩

/-- **The postcondition in a memory that agrees** on the claim's own bytes and its blocks. -/
theorem post_agree (he : c.Entry) {d : MachineData} (h : ClosPost c.toClosArgs c.m0 cur d) {d' : DataMem}
    (hd : ∀ q, AllocRd (c.S + frameSize) c.R c.W c.m0 cur q → d'.get? q = d.dmem.get? q) :
    ClosPost c.toClosArgs c.m0 cur { d with dmem := d' } := by
  obtain ⟨hdf, hs, hp, hb, hap, hpt⟩ := h
  have hbl : ∀ q, InWords cur q → d'.get? q = d.dmem.get? q := fun q hq ↦ hd q (.inr (.inr (.inr (.inr hq))))
  refine ⟨hdf, hs, hp, fun b hb' ↦ ?_, hap, fun t' a b ↦ PartIn.agree (hpt t' a b) (fun b' hb' ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ ?_) fun q ⟨b', hb', hq⟩ ↦ ?_⟩
  · obtain ⟨b1, b2, b3, b4⟩ := hb b hb'
    exact ⟨b1, b2, fun i hi ↦ by rw [hbl _ ⟨b, hb', inRange_base_add hi⟩]; exact b3 i hi, b4⟩
  · exact (hb b' (hp.mem_iff.mpr (mem_prevBlocks.mpr ⟨t', a, b, hb'⟩))).2.2.2.1
  · exact hd q (AllocRd.nil (.inr (.inl ((slot_num he a b).2.2 q hq))))
  · exact hd q (AllocRd.nil (.inl (he.names q hq)))
  · exact hbl q ⟨b', hp.mem_iff.mpr (mem_prevBlocks.mpr ⟨t', a, b, hb'⟩), hq⟩

end

section
variable [Host] {c : CC} {k : Nat} {rt : Runtime} {tb : BitVec 64} {stop : MachineState → Prop} {cur : List Region} {g : Nat → BitVec 64}
  {st st' : MachineState} {t : Nat}

/-- **The slot's address** (100 to 105). -/
theorem run_freed (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur freed (P_end c t cur) g st) :
    Eventually (c.x.tr rt cur) (fun st' ↦ ∃ g', c.x.At k cur slot (P_slot c t cur) g' st') st := by
  obtain ⟨hs, hn, ih, hC, h29, hE⟩ := hA.at2.p
  refine hA.walk hp wFreed ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨gOf σSlot (freed.envAt k g st.data), ?_⟩, trivial⟩
  have hw := edgeOk2_within ok_freed
  have hg : ∀ j < 36, gOf σSlot (freed.envAt k g st.data) j = g j := fun j hj ↦ gOf_lt (m := 36) (by decide) hj _
  have hsm : ∀ q, ¬ InRange c.base (frameSize + 8) q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    frame_same hA (mA := []) rfl hC.bg hm hw (by decide) hq
  have hC' := hC.frame he (g' := gOf σSlot (freed.envAt k g st.data)) hm.df (hm.kept_ro hA.at2.wf) (fun j hj ↦ hg j (by omega)) (hg _ (by decide))
    (hg _ (by decide)) (hg _ (by decide)) hsm
  have h48 : gOf σSlot (freed.envAt k g st.data) 48 = c.e.slot t := slot_eval (E := freed.envAt k g st.data) h29 hC.g33
  have h36 : gOf σSlot (freed.envAt k g st.data) 36 = BitVec.ofNat 64 (numberTask (taskHints c.ls t)).1.length := by
    show (Sym.load 0 216 8).eval (freed.envAt k g st.data) = _
    refine load_word ?_
    rw [base0 (B := freed) (more := []) rfl hC.bg k st.data, ← addr_add c.base 200 16]
    exact hE.hdr.2.2.1
  have hE' := hE.agree (g' := gOf σSlot (freed.envAt k g st.data)) rfl rfl
    (fun b hb ↦ (hC.held.own b (hC.perm.mem_iff.mpr (List.mem_append_left _ hb))).2.1)
    (fun a n ha ↦ fun q hq ↦ frame_obj he hA (mA := []) rfl hC.bg hm hw (a := a) (n := n) (by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ha; omega) (fun l hl ↦ by
      simp only [limR, List.mem_cons, List.not_mem_nil, or_false] at hl
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ha
      subst hl
      exact .inl ⟨rfl, by simp only; omega⟩) hq)
    (fun q hq ↦ hsm q (off_frame he hC.held (.inl (.inl (he.names q hq))))) fun q hq ↦ hsm q (off_frame he hC.held (.inr (.inr (hq.left.perm hC.perm.symm))))
  obtain ⟨n1, -, n3⟩ := slot_num he hC.lo hC.hi
  refine step1 (B := slot) (gh := 48) (n := 56) he rfl (by decide) rfl hA hm hpc ok_freed hC'.bg hC'.held.own (by decide)
    (by rw [h48]; exact win_slot he hC.lo hC.hi (by decide)) (fun i hi ↦ ?_) (by rw [h48]; exact n1) (fun q hq ↦ ?_)
    ⟨hs, hn, ih, hC', (hg _ (by decide)).trans h29, hE', h48, h36⟩
  · rw [h48]
    exact hm.kept_ro hA.at2.wf _ (hA.mapped (.inr (.inl (n3 _ (inRange_base_add hi)))) (he.fn.own _ (.inr (n3 _ (inRange_base_add hi)))).1)
  · simp only [slot, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    rw [Env.base_eq (win_at (B := slot) (more := [(48, 56)]) rfl (gOf σSlot (freed.envAt k g st.data)) k st'.data 0 rfl), h48]
    refine Eq.trans ?_ (BitVec.add_zero _).symm
    exact slot_eval (E := slot.envAt k (gOf σSlot (freed.envAt k g st.data)) st'.data) ((hg _ (by decide)).trans h29) hC'.g33

/-- **The task's part in its slot**: what the writes leave. -/
theorem slot_done (he : c.Entry) (hA : c.x.At k cur slot (P_slot c t cur) g st) {S : SState} (hS : S ∈ [wSlot.S0, wSlot.S1])
    (hm : Match (slot.envAt k g st.data) S st'.data) : ∃ hs, Dn c cur st'.data (t + 1) hs := by
  obtain ⟨hs, hn, ih, hC, h29, hE, h48, h36⟩ := hA.at2.p
  obtain ⟨hw, m1, m2⟩ := mem_slot S hS
  have b0 := base0 (B := slot) (more := [(48, 56)]) rfl hC.bg k st.data
  have hb0 := base_at (B := slot) (more := [(48, 56)]) rfl hC.bg k st.data (r := 0) (by decide) rfl
  have hr6 := win_at (B := slot) (more := [(48, 56)]) rfl g k st.data 0 rfl
  rw [h48] at hr6
  have hk1 := hm.kept_ro hA.at2.wf
  obtain ⟨n1, -, n3⟩ := slot_num he hC.lo hC.hi
  have hd : ∀ q, ¬ InRange c.base (frameSize + 8) q → ¬ InRange (c.e.slot t) 56 q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun q h1 h2 ↦ hm.sameOutside_within hA.at2.wf hw q fun ⟨l, hl, b, sz, hb, h3, h4⟩ ↦ by
      simp only [limO, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · cases hb0.symm.trans hb
        obtain ⟨i, hi, rfl⟩ := addr_of_range (b := c.base) (n := frameSize + 8) h3 (Nat.lt_of_lt_of_le h4 (Nat.add_le_add_left (by decide) _))
        exact h1 (inRange_base_add hi)
      · cases hr6.symm.trans hb
        obtain ⟨i, hi, rfl⟩ := addr_of_range (n := 56) h3 h4
        exact h2 (inRange_base_add hi)
  have hro : ∀ q, c.R q ∨ HeapGot q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hd q (off_frame he hC.held (.inl hq)) fun h ↦ ((CC.ok he).rd hq).2.1 (n3 q h)
  have hbl : ∀ q, InWords cur q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hd q (off_frame he hC.held (.inr (.inr hq))) fun h ↦ by
      obtain ⟨b, hb, hq⟩ := hq
      exact (hC.held.own b hb).2.2 _ hq (.inr (.inl (n3 q h)))
  have hsl : ∀ i < 56, ∀ j < 328, c.e.slot t + BitVec.ofNat 64 i ≠ c.base + BitVec.ofNat 64 j := fun i hi j hj e ↦
    off_frame he hC.held (.inr (.inl (n3 _ (inRange_base_add hi)))) (e ▸ inRange_base_add hj)
  have hE' := hE.agree (g' := g) (d' := st'.data.dmem) rfl rfl
    (fun b hb ↦ (hC.held.own b (hC.perm.mem_iff.mpr (List.mem_append_left _ hb))).2.1)
    (fun a n ha ↦ fun q hq ↦ frame_obj he hA (mA := [(48, 56)]) rfl hC.bg hm hw (a := a) (n := n) (by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ha; omega) (fun l hl ↦ by
      simp only [limO, List.mem_cons, List.not_mem_nil, or_false] at hl
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ha
      rcases hl with rfl | rfl
      · exact .inl ⟨rfl, by simp only; omega⟩
      · exact .inr ⟨_, 56, hr6, Nat.le_refl 56, fun j hj h ↦ by
          obtain ⟨i, hi, e⟩ := at_off h
          exact hsl j hj i hi e⟩) hq)
    (fun q hq ↦ hro q (.inl (he.names q hq))) fun q hq ↦ hbl q (hq.left.perm hC.perm.symm)
  -- the slot's words
  have w : ∀ {o : Nat} {v : Sym} {x : Nat}, o + 8 ≤ 56 → (∀ l < 8, findWrite 6 (o + l) S.mem = some (v, l)) → (v.eval (slot.envAt k g st.data)).toNat = x →
      WordAt st'.data.dmem (c.e.slot t + BitVec.ofNat 64 o) 8 x := fun ho hf hx ↦
    word_write hm hr6 ho hf hx (Nat.lt_of_lt_of_le (hx ▸ BitVec.isLt _) (by decide))
  have ld : ∀ {o v : Nat}, WordAt st.data.dmem (c.base + BitVec.ofNat 64 o) 8 v → ((Sym.load 0 o 8).eval (slot.envAt k g st.data)).toNat = v := fun {o v} h ↦ by
    rw [show (Sym.load 0 o 8).eval (slot.envAt k g st.data) = _ from load_word (by rw [b0]; exact h), toNat_of_ofNat rfl]
    exact Nat.lt_of_lt_of_le (Next.word_lt h) (by decide)
  obtain ⟨d0, d1, d2, dl⟩ := hE.hdr
  have e24 : c.e.slot t + 24#64 = c.e.slot t + BitVec.ofNat 64 24 := rfl
  have w0 := w (o := 0) (by decide) (fun l hl ↦ (m1 l hl).1) (ld (o := 200) d0)
  have w1 := w (o := 8) (by decide) (fun l hl ↦ (m1 l hl).2.1) (ld (o := 208) (by rw [← addr_add c.base 200 8]; exact d1))
  have w2 := w (o := 16) (x := (numberTask (taskHints c.ls t)).1.length) (by decide) (fun l hl ↦ (m1 l hl).2.2.1) (by
    show (g 36).toNat = _
    exact toNat_of_ofNat h36 (Nat.lt_of_lt_of_le (Next.word_lt d2) (by decide)))
  have w3 := w (o := 24) (x := ih.cap.toNat) (by decide) (fun l hl ↦ (m1 l hl).2.2.2.1) (congrArg BitVec.toNat hE.g44)
  have w4 := w (o := 32) (by decide) (fun l hl ↦ (m1 l hl).2.2.2.2.1) (ld (o := 16) hE.ptr)
  have w5 := w (o := 40) (by decide) (fun l hl ↦ (m1 l hl).2.2.2.2.2) (ld (o := 24) hE.len)
  have w6 : WordAt st'.data.dmem (c.e.slot t + BitVec.ofNat 64 48) 1 (numberTask (taskHints c.ls t)).2.2.toNat :=
    word_write hm hr6 (o := 48) (by decide) m2 (by
      show (UnOp.apply .trunc .W8 (g 49)).toNat = _
      simp only [UnOp.apply, toNat_ext, toNat_low, Width.bits]
      exact hE.flag) (by cases (numberTask (taskHints c.ls t)).2.2 <;> decide)
  rw [BitVec.add_zero] at w0
  let hs' : Nat → PartHdr := fun t' ↦ if t' = t then ⟨hn, ih⟩ else hs t'
  have e1 : hs' t = ⟨hn, ih⟩ := ite_eq_left rfl
  have e2 : ∀ t' < t, hs' t' = hs t' := fun t' h ↦ ite_eq_right (Nat.ne_of_lt h)
  refine ⟨hs', hm.df.trans hC.df, ?_, hC.held.kept hk1, fun q hq ↦ (hro q hq).trans (hC.ro q hq), fun t' a b ↦ ?_⟩
  · rw [prevBlocks_succ hC.lo e2, e1]
    exact hC.perm.trans List.perm_append_comm
  · rcases Nat.lt_succ_iff_lt_or_eq.mp b with h | rfl
    · rw [e2 t' h]
      refine PartIn.agree (hC.parts t' a h) (fun b' hb' ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ hro q (.inl (he.names q hq))) fun q ⟨b', hb', hq⟩ ↦ ?_
      · exact (hC.held.own b' (hC.perm.mem_iff.mpr (List.mem_append_right _ (mem_prevBlocks.mpr ⟨t', a, h, hb'⟩)))).2.1
      · have h' := Nat.lt_trans h hC.hi
        exact hd q (off_frame he hC.held (.inr (.inl ((slot_num he a h').2.2 q hq)))) (slot_apart he a h' hC.lo hC.hi (Nat.ne_of_gt h) hq)
      · exact hbl q ⟨b', hC.perm.mem_iff.mpr (List.mem_append_right _ (mem_prevBlocks.mpr ⟨t', a, h, hb'⟩)), hq⟩
    · rw [e1]
      refine ⟨⟨⟨w0, w1, w2, dl⟩, hE.capN, fun i hi ↦ ⟨(hE'.names i hi).1.1, (hE'.names i hi).2⟩, ⟨w3, ?_, ?_, hE.le⟩, hE.capI, hE'.ids, w6⟩,
        fun i hi ↦ (hE'.names i hi).1.2⟩
      · rw [e24, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]; exact w4
      · rw [e24, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]; exact w5

/-- **From a return**: the walk's end. -/
theorem go_ret (he : c.Entry) (h : st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    (∀ g, calleeSaved g = true → st.data.regs.get64 g = c.m0.regs.get64 g) ∧ ClosPost c.toClosArgs c.m0 cur st.data) (n : Nat) :
    GO rt tb stop c n cur st :=
  AllocGo.wait (fun _ _ ⟨h1, h2, h3, h⟩ hd ↦ ⟨h1, h2, h3, post_agree he h hd⟩) n st h

/-- **The slot's writes** (105): the next task, or the return. -/
theorem go_slot (he : c.Entry) (hp : Placed code k) {n : Nat} (hA : c.x.At k cur slot (P_slot c t cur) g st)
    (ih : t + 1 < c.stop → ∀ g' st2, c.x.At k cur task (P_task c (t + 1) cur) g' st2 → GO rt tb stop c n cur st2) : GO rt tb stop c n cur st := by
  obtain ⟨hs, hn, hi, hC, -⟩ := id hA.at2.p
  have hlo := hC.lo
  have hhi := hC.hi
  have h32 := hC.g32
  have h33 := hC.g33
  have hlt := stop_lt he
  have h33' : (Sym.bin .add .W64 (.var 33) (.lit 1)).eval (slot.envAt k g st.data) = BitVec.ofNat 64 (t + 1) := by
    show BinOp.apply .add .W64 (g 33) (BitVec.ofNat 64 1) = _
    rw [h33, add64, ← BitVec.ofNat_add]
  have hcd : ((SBool.cmp .eq .W64 (.bin .add .W64 (.var 33) (.lit 1)) (.var 32)).not).eval (slot.envAt k g st.data) = decide (t + 1 ≠ c.stop) := by
    rw [eval_not, eval_cmpEq, decide_not, h33']
    congr 1
    refine decide_eq_decide.mpr ?_
    show BitVec.ofNat 64 (t + 1) = g 32 ↔ _
    rw [h32]
    exact ⟨fun h ↦ (toNat_of_ofNat rfl (by omega)).symm.trans (toNat_of_ofNat h hlt), fun h ↦ by rw [h]⟩
  refine .runs (hA.walk hp wSlot ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), trivial⟩)
  · have hne := of_decide_eq_true (hcd.symm.trans hc.1)
    obtain ⟨hs', hD⟩ := slot_done he hA (by simp) hm
    have hg : ∀ j < 23, gOf σNextTask (slot.envAt k g st.data) j = g j := fun j hj ↦ gOf_lt (m := 23) (by decide) hj _
    refine ih (by omega) _ st' (at_task he hA hm hpc ok_slot (hs := hs') ⟨hD.df, hC.bg.keep fun j hj ↦ hg j (by omega), (hg _ (by decide)).trans hC.g22,
      h32, h33', Nat.le_succ_of_le hlo, by omega, hD.perm, hD.held, hD.ro, hD.parts⟩ ?_)
    show BinOp.apply .add .W64 (g 22) (BitVec.ofNat 64 8) = _
    rw [hC.g22, add64]
  · have he1 := Classical.not_not.mp (of_decide_eq_false (hcd.symm.trans hc.1))
    obtain ⟨hs', hD⟩ := slot_done he hA (by simp) hm
    obtain ⟨h1, h2, h3⟩ := hA.exit hm hpc (lim := limO) ok_exit.2
    exact go_ret he ⟨h1, h2, h3, hD.post (Nat.le_of_eq he1.symm) (by rw [he1])⟩ n

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
