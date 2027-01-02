module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Malloc
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.CallStep

/-!
# `Plan::new::{closure#0}` (x86-64): phase two, the loop over the task's hints

- `go_loop` (164): the call of `next`. `end2`, `to_hint2`, `to_store2`, `go_next2` (168): to the task's end, an id's store, or the ids' growth.
- `run_store` (159): the id. `max_eval`, `run_hint2` (198): the new capacity. `go_grow` (212): `realloc`. `go_grown` (219): its failure stops the run.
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

section
variable [Host] (c : CC) (t : Nat)

/-- After `next`, called with `R` hints left. -/
def P_next2 (R : Nat) (cur : List Region) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ r, P2 c t (fun g p names ids pr ↦ Res c g t p names ids pr) r cur g d ∧ R = r + (if (g 34).setWidth 32 = 0#32 then 0 else 1)

/-- The ids' block full: ghost 50 the size hint's lower bound, with this hint. -/
def P_hint2 (r : Nat) : List Region → (Nat → BitVec 64) → MachineData → Prop :=
  P2 c t (fun g p names ids pr ↦ More c t g 35 p names ids pr ∧ ids.length = (g 44).toNat ∧ (g 50).toNat ≤ (p.rem c.ls).length + 1) r

/-- Before `realloc`: ghost 54 the new capacity. -/
def P_grow (r : Nat) : List Region → (Nat → BitVec 64) → MachineData → Prop :=
  P2 c t (fun g p names ids pr ↦ More c t g 35 p names ids pr ∧ ids.length = (g 44).toNat ∧ (g 44).toNat < (g 54).toNat ∧ (g 54).toNat < 2 ^ 34) r

/-- After it: the ids in the new block at ghost 47, or none. -/
def P_grown (r : Nat) (cur : List Region) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG c g ∧ (g 47 = 0#64 → Host.refuses) ∧ (g 47 = 0#64 ∨ ∃ hs h names pr p ids, Cm c cur g d t hs (h.blocks ++ idsBlk (g 47) (g 44).toNat) ∧ g 29 = c.e.slots ∧
    NumS c d.dmem 200 h names pr p ∧ (p.rem c.ls).length = r ∧ IdsAt d.dmem (g 47) (g 44).toNat ids ∧ g 45 = BitVec.ofNat 64 ids.length ∧
    ids.length < (g 44).toNat ∧ More c t g 35 p names ids pr)

end

end

public section

section
variable [Host] {c : CC} {t : Nat}

/-- **The new capacity's candidate**: `max (cap + n) (2 cap)`. -/
theorem max_eval {E : Env} {a b : Nat} (h44 : E.vars 44 = BitVec.ofNat 64 a) (h50 : E.vars 50 = BitVec.ofNat 64 b) (ha : a < 2 ^ 34) (hb : b < 2 ^ 34) :
    maxT.eval E = BitVec.ofNat 64 (max (a + b) (2 * a)) := by
  have h1 : sumT.eval E = BitVec.ofNat 64 (a + b) := by
    show BinOp.apply .add .W64 (E.vars 44) (E.vars 50) = _
    rw [h44, h50, add64, ← BitVec.ofNat_add]
  have h2 : dblT.eval E = BitVec.ofNat 64 (2 * a) := by
    show BinOp.apply .add .W64 (E.vars 44) (E.vars 44) = _
    rw [h44, add64, ← BitVec.ofNat_add, ← Nat.two_mul]
  have hu := ult_eval (E := E) h1 h2 (by omega) (by omega)
  have he : (SBool.cmp .eq .W64 sumT dblT).eval E = decide (a + b = 2 * a) := by
    rw [eval_cmpEq, h1, h2]
    exact decide_eq_decide.mpr ⟨fun h ↦ (toNat_of_ofNat rfl (by omega)).symm.trans (toNat_of_ofNat h (by omega)), fun h ↦ by rw [h]⟩
  show (if (!(SBool.cmp .ult .W64 sumT dblT).eval E && !(SBool.cmp .eq .W64 sumT dblT).eval E) = true then sumT.eval E else dblT.eval E) = _
  rw [hu, he, h1, h2]
  by_cases h : 2 * a < a + b
  · rw [decide_eq_false (show ¬ a + b < 2 * a by omega), decide_eq_false (show ¬ a + b = 2 * a by omega), ite_eq_left (by decide), Nat.max_eq_left (by omega)]
  · rw [Nat.max_eq_right (by omega), ite_eq_right]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    omega

/-- **At most `isize::MAX / 4`.** -/
theorem cap_eval {E : Env} {m : Nat} (h : maxT.eval E = BitVec.ofNat 64 m) (hm : m < 2 ^ 40) :
    ((SBool.cmp .ult .W64 maxT capMaxS).not.and (SBool.cmp .eq .W64 maxT capMaxS).not).eval E = false := by
  show (!(SBool.cmp .ult .W64 maxT capMaxS).eval E && !(SBool.cmp .eq .W64 maxT capMaxS).eval E) = false
  rw [ult_eval (E := E) (b := capMaxS) (y := 2305843009213693951) h rfl (by omega) (by decide), decide_eq_true (by omega)]
  rfl

theorem five_eval {E : Env} {m : Nat} (h : maxT.eval E = BitVec.ofNat 64 m) (hm : m < 2 ^ 40) :
    ((SBool.cmp .ult .W64 maxT (.lit 5)).not).eval E = decide (5 ≤ m) := by
  rw [eval_not, ult_eval (E := E) (b := .lit 5) (y := 5) h rfl (by omega) (by decide), ← decide_not]
  exact decide_eq_decide.mpr Nat.not_lt

/-- The next number's place. -/
theorem store_eval {E : Env} {b : Sym} {ptr : BitVec 64} {n : Nat} (hb : b.eval E = ptr) (h45 : E.vars 45 = BitVec.ofNat 64 n) :
    (Sym.bin .add .W64 b (.bin .mul .W64 (.var 45) (.lit 4))).eval E = ptr + BitVec.ofNat 64 (4 * n) := by
  show BinOp.apply .add .W64 (b.eval E) (BinOp.apply .mul .W64 (E.vars 45) (BitVec.ofNat 64 4)) = _
  rw [hb, h45, add64]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- The ids after a leaf in the frame. -/
theorem IdsAt.frame (he : c.Entry) {cur : List Region} {g : Nat → BitVec 64} {m : MachineData} {hs : Nat → PartHdr} {h : NumHeap} {ptr : BitVec 64} {cap : Nat}
    {ids : List Nat} (hC : Cm c cur g m t hs (h.blocks ++ idsBlk ptr cap)) (hI : IdsAt m.dmem ptr cap ids) {d' : DataMem}
    (hd : ∀ q, ¬ InRange c.base (frameSize + 8) q → d'.get? q = m.dmem.get? q) : IdsAt d' ptr cap ids := by
  have hmi : (ptr, 4 * cap) ∈ cur := hC.perm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  exact hI.agree (hC.held.own _ hmi).2.1 fun q hq ↦ hd q (off_frame he hC.held (.inr (.inr ⟨_, hmi, hq⟩)))

end

section
variable [Host] {c : CC} {k : Nat} {rt : Runtime} {tb : BitVec 64} {stop : MachineState → Prop} {cur : List Region} {g : Nat → BitVec 64}
  {st st' : MachineState} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {t : Nat}

/-- **The next hint** (164 to 168). -/
theorem go_loop (he : c.Entry) (hp : Placed code k) (hNx : NextFn rt c.S tb stop) {r n : Nat} (hA : c.x.At k cur loop (P_loop c t r cur) g st)
    (ih : ∀ cur' g' st2, c.x.At k cur' next2 (P_next2 c t r cur') g' st2 → GO rt tb stop c n cur' st2) : GO rt tb stop c (n + 3) cur st := by
  obtain ⟨hs, h, names, pr, p, ids, hC, h29, hN, hrl, hI, h45, hPr⟩ := hA.at2.p
  refine .runs (hA.walk hp wLoop ⟨rfl, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ (.inr ?_), trivial⟩)
  have hw := callOk2_within ok_loop
  have hsame : ∀ q, ¬ InRange c.base (frameSize + 8) q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    frame_same hA (mA := []) rfl hC.bg hm hw (by decide) hq
  have hC1 := hC.frame he (g' := g) hm.df (hm.kept_ro hA.at2.wf) (fun _ _ ↦ rfl) rfl rfl rfl hsame
  have hN1 := hN.leaf he hA rfl hC hm hw (by decide) (by decide)
  have hI1 := hI.frame he hC hsame
  have b0 := base0 (B := loop) (more := []) rfl hC.bg k st.data
  obtain ⟨r1, r2⟩ := call_loop
  have pt : ∀ o : Nat, (Sym.ptr 0 o).eval (loop.envAt k g st.data) = c.base + BitVec.ofNat 64 o := fun o ↦ by
    show (loop.envAt k g st.data).base 0 + BitVec.ofInt 64 o = _
    rw [b0, BitVec.ofInt_natCast]
  refine go_next (B := next2) (P' := fun cur' ↦ P_next2 c t r cur') (extra := idsBlk (g 43) (g 44).toNat) (ids := ids) he hNx hA rfl hm hpc.1 hpc.2
    ok_loop hC.bg hC1 hN1 hPr (.inr rfl) (((hm.regs .rsp _ r1).trans (pt 0)).trans (BitVec.add_zero _)) ((hm.regs .rdi _ r2).trans (pt 200))
    (fun a n h ↦ clim_ok.2 (a, n) h) rfl (by decide) rfl rfl (fun cur' g' st2 h' names' pr' p' hgj hC' hN' hR hl hx ↦ ?_) ih
  have e43 := hgj 43 (by decide) (by decide)
  have e44 := hgj 44 (by decide) (by decide)
  refine ⟨_, ⟨hs, h', names', pr', p', ids, by rw [e43, e44]; exact hC', (hgj 29 (by decide) (by decide)).trans h29, hN', rfl, ?_,
    (hgj 45 (by decide) (by decide)).trans h45, hR⟩, by rw [← hrl, hl]⟩
  rw [e43, e44]
  have hmi : (g 43, 4 * (g 44).toNat) ∈ cur' := hC'.perm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  exact hI1.agree (hC'.held.own _ hmi).2.1 fun q hq ↦ hx q ⟨_, List.mem_singleton_self _, hq⟩

omit [Host] in
theorem cap_pos {g : Nat → BitVec 64} {d : DataMem} {ptr : BitVec 64} {ids : List Nat} (hI : IdsAt d ptr (g 44).toNat ids) : g 44 ≠ 0 := fun h ↦ by
  have := hI.pos; rw [h] at this; exact absurd this (by decide)

omit [Host] in
/-- The ids' header's block. -/
theorem ids_blk {g : Nat → BitVec 64} {d : DataMem} {ids : List Nat} (hI : IdsAt d (g 43) (g 44).toNat ids) :
    (VecHdr.mk (g 44) (g 43)).block 4 = idsBlk (g 43) (g 44).toNat := by simp only [VecHdr.block, cap_pos hI, ↓reduceIte, idsBlk]

/-- The ids' words after a leaf to the task's end. -/
theorem end2_word (he : c.Entry) (hA : c.x.At k cur next2 P g st) (hb : BaseG c g) {S : SState} (hS : S ∈ [wNext2.S0, wNext2.S2])
    (hm : Match (next2.envAt k g st.data) S st'.data) {o : Nat} {v : Sym} (hw : (⟨0, o, 8, v⟩ : Write) ∈ idsWords) (ho : 8 ≤ o ∧ o + 8 ≤ 200) :
    WordAt st'.data.dmem (c.base + BitVec.ofNat 64 o) 8 (v.eval (next2.envAt k g st.data)).toNat := by
  have h := word_of hA (w := ⟨0, o, 8, v⟩) (List.mem_append_right _ hw) rfl
  simp only at h
  rw [base0 (B := next2) (more := []) rfl hb k st.data] at h
  exact word_agree h fun q hq ↦ frame_obj he hA (mA := []) rfl hb hm (mem_end.2 S hS).2 (a := o) (n := 8) (by omega) (fun l hl ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact .inl ⟨rfl, by simp only; omega⟩) hq

/-- **After `next`: the task's end** (168 to 100). -/
theorem end2 (he : c.Entry) {R : Nat} (hA : c.x.At k cur next2 (P_next2 c t R cur) g st) {hs : Nat → PartHdr} {h : NumHeap} {names : List (String × Nat)}
    {ids : List Nat} {pr : Bool} {p : IterPos} (hC : Cm c cur g st.data t hs (h.blocks ++ idsBlk (g 43) (g 44).toNat)) (hN : NumS c st.data.dmem 200 h names pr p)
    (hI : IdsAt st.data.dmem (g 43) (g 44).toNat ids) (h45 : g 45 = BitVec.ofNat 64 ids.length) (hR : Res c g t p names ids pr) {S : SState}
    (hS : S ∈ [wNext2.S0, wNext2.S2]) (hne : (g 34).setWidth 32 ≠ 1#32) (hm : Match (next2.envAt k g st.data) S st'.data)
    (hw : writesWithin S lim0 = true) : EndF c (gOf σEnd2 (next2.envAt k g st.data)) st'.data.dmem t h.hn ⟨g 44, g 43⟩ := by
  have hI' : IdsAt st'.data.dmem (g 43) (g 44).toNat ids := hI.frame he hC fun q hq ↦ frame_same hA (mA := []) rfl hC.bg hm hw (by decide) hq
  have hlen : ids.length < 2 ^ 64 := Nat.lt_of_le_of_lt hI.len (g 44).isLt
  have hcap : 4 * (g 44).toNat < 2 ^ 63 := by have := hI.small; omega
  obtain ⟨-, hre, hPr⟩ := hR.resolve_right fun h ↦ hne h.1
  have w1 : WordAt st'.data.dmem (c.base + BitVec.ofNat 64 16) 8 (g 43).toNat :=
    end2_word he hA hC.bg hS hm (o := 16) (v := .var 43) (List.mem_cons_of_mem _ List.mem_cons_self) (by decide)
  have w2 : WordAt st'.data.dmem (c.base + BitVec.ofNat 64 24) 8 (g 45).toNat :=
    end2_word he hA hC.bg hS hm (o := 24) (v := .var 45) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by decide)
  rw [h45, toNat_of_ofNat rfl hlen] at w2
  have hC' : Cm c cur g st.data t hs (h.blocks ++ (VecHdr.mk (g 44) (g 43)).block 4) := by rw [ids_blk hI]; exact hC
  exact end_facts (ids := ids) he hA (hrs := rfl) hC.bg hm hw hC' hN hre hPr (mem_end.2 S hS).1 w1 w2 hI.len hcap hI'.vals rfl rfl

/-- **After `next`: the ids' block is full** (168 to 198). -/
theorem to_hint2 (he : c.Entry) {R r : Nat} (hA : c.x.At k cur next2 (P_next2 c t R cur) g st) {hs : Nat → PartHdr} {h : NumHeap} {names : List (String × Nat)}
    {ids : List Nat} {pr : Bool} {p : IterPos} (hC : Cm c cur g st.data t hs (h.blocks ++ idsBlk (g 43) (g 44).toNat)) (h29 : g 29 = c.e.slots)
    (hN : NumS c st.data.dmem 200 h names pr p) (hrl : (p.rem c.ls).length = r) (hI : IdsAt st.data.dmem (g 43) (g 44).toNat ids)
    (h45 : g 45 = BitVec.ofNat 64 ids.length) (hM : More c t g 35 p names ids pr) (hf : ids.length = (g 44).toNat) {S : SState} {σ : List (Nat × Sym)}
    (hm : Match (next2.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + hint2.i)) (hok : edgeOk2 σ next2 hint2 6 S limR = true)
    (hσ : ∀ q ∈ σ, 50 ≤ q.1) (hle : (gOf σ (next2.envAt k g st.data) 50).toNat ≤ (p.rem c.ls).length + 1) :
    c.x.At k cur hint2 (P_hint2 c t r cur) (gOf σ (next2.envAt k g st.data)) st' := by
  have hw := edgeOk2_within hok
  have hg : ∀ j < 50, gOf σ (next2.envAt k g st.data) j = g j := fun j hj ↦ gOf_lt hσ hj _
  have hsm : ∀ q, ¬ InRange c.base (frameSize + 8) q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    frame_same hA (mA := []) rfl hC.bg hm hw (by decide) hq
  have hC' := hC.frame he (g' := gOf σ (next2.envAt k g st.data)) hm.df (hm.kept_ro hA.at2.wf) (fun j hj ↦ hg j (by omega)) (hg _ (by decide))
    (hg _ (by decide)) (hg _ (by decide)) hsm
  obtain ⟨v, v1, v2⟩ := hM
  exact step0 (B := hint2) he rfl (by decide) rfl rfl hA hm hpc hok hC'.bg hC'.held.own
    ⟨hs, h, names, pr, p, ids, by rw [hg 43 (by decide), hg 44 (by decide)]; exact hC', (hg _ (by decide)).trans h29,
      hN.leaf he hA rfl hC hm hw (by decide) (by decide), hrl, by rw [hg 43 (by decide), hg 44 (by decide)]; exact hI.frame he hC hsm,
      (hg _ (by decide)).trans h45, ⟨v, (congrArg (BitVec.setWidth 32) (hg 35 (by decide))).trans v1, v2⟩, by rw [hg 44 (by decide)]; exact hf, hle⟩

/-- **After `next`: room for the id** (168 to 159). -/
theorem to_store2 (he : c.Entry) {R r : Nat} (hA : c.x.At k cur next2 (P_next2 c t R cur) g st) {hs : Nat → PartHdr} {h : NumHeap} {names : List (String × Nat)}
    {ids : List Nat} {pr : Bool} {p : IterPos} (hC : Cm c cur g st.data t hs (h.blocks ++ idsBlk (g 43) (g 44).toNat)) (h29 : g 29 = c.e.slots)
    (hN : NumS c st.data.dmem 200 h names pr p) (hrl : (p.rem c.ls).length = r) (hI : IdsAt st.data.dmem (g 43) (g 44).toNat ids)
    (h45 : g 45 = BitVec.ofNat 64 ids.length) (hM : More c t g 35 p names ids pr) (hf : ids.length ≠ (g 44).toNat)
    (hm : Match (next2.envAt k g st.data) wNext2.S3 st'.data) (hpc : st'.pc = Host.addrOf (k + store.i)) :
    c.x.At k cur store (P_store c t r cur) (gOf σStore (next2.envAt k g st.data)) st' := by
  have hok := ok_next2.2.2.1
  have hw := edgeOk2_within hok
  have hlen := hI.len
  have hg : ∀ j < 46, gOf σStore (next2.envAt k g st.data) j = g j := fun j hj ↦ gOf_lt (m := 46) (by decide) hj _
  have hsm : ∀ q, ¬ InRange c.base (frameSize + 8) q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    frame_same hA (mA := []) rfl hC.bg hm hw (by decide) hq
  have hC' := hC.frame he (g' := gOf σStore (next2.envAt k g st.data)) hm.df (hm.kept_ro hA.at2.wf) (fun j hj ↦ hg j (by omega)) (hg _ (by decide))
    (hg _ (by decide)) (hg _ (by decide)) hsm
  have e46 : gOf σStore (next2.envAt k g st.data) 46 = g 43 + BitVec.ofNat 64 (4 * ids.length) :=
    store_eval (E := next2.envAt k g st.data) (b := .var 43) rfl h45
  exact at_store he hA hm hpc hok ⟨hs, h, names, pr, p, ids, by rw [hg 43 (by decide), hg 44 (by decide)]; exact hC',
    (hg _ (by decide)).trans h29, hN.leaf he hA rfl hC hm hw (by decide) (by decide), hrl,
    by rw [hg 43 (by decide), hg 44 (by decide)]; exact hI.frame he hC hsm, (hg _ (by decide)).trans h45, hM,
    by rw [hg 44 (by decide)]; omega, by rw [hg 43 (by decide)]; exact e46⟩

/-- **After `next`** (168). -/
theorem go_next2 (he : c.Entry) (hbud : rt.budget ≤ c.S) (hp : Placed code k) {R E : Nat} (hA : c.x.At k cur next2 (P_next2 c t R cur) g st)
    (hEnd : ∀ m, E ≤ m → ∀ cur' g' st2, c.x.At k cur' freed (P_end c t cur') g' st2 → GO rt tb stop c m cur' st2) {m : Nat}
    (hStore : ∀ r, R = r + 1 → ∀ g' st2, c.x.At k cur store (P_store c t r cur) g' st2 → GO rt tb stop c m cur st2)
    (hHint : ∀ r, R = r + 1 → ∀ g' st2, c.x.At k cur hint2 (P_hint2 c t r cur) g' st2 → GO rt tb stop c m cur st2) (hm' : 1 + E ≤ m) :
    GO rt tb stop c m cur st := by
  obtain ⟨r, ⟨hs, h, names, pr, p, ids, hC, h29, hN, hrl, hI, h45, hR⟩, hRr⟩ := hA.at2.p
  have b0 := base0 (B := next2) (more := []) rfl hC.bg k st.data
  have hnum := tbl_num hC hN
  have lm : (Sym.load 0 176 8).eval (next2.envAt k g st.data) = BitVec.ofNat 64 h.t.mask := load_word (by
    rw [b0, ← addr_add c.base 168 8]; exact hN.num.2.2.2.1.mask)
  have lc : (Sym.load 0 168 8).eval (next2.envAt k g st.data) = h.ctrl := load_wordAt' (by rw [b0]; exact hN.num.2.2.2.1.ptr)
  have hmask := mask_eval lm hnum.1
  have h1 := one_eval (E := next2.envAt k g st.data) (x := g 34) rfl
  have hfr := front_eval he hN b0
  have h256 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 256 8) (.load 0 256 8)) (.lit 0)).eval (next2.envAt k g st.data) = true := by
    rw [eval_isZero]; exact decide_eq_true hfr.1
  have h240 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 240 8) (.load 0 240 8)) (.lit 0)).eval (next2.envAt k g st.data) =
      decide ((Sym.load 0 240 8).eval (next2.envAt k g st.data) = 0#64) := eval_isZero
  have hlen := hI.len
  have hcl := (g 44).isLt
  have hful : (SBool.cmp .eq .W64 (.var 45) (.var 44)).not.eval (next2.envAt k g st.data) = decide (ids.length ≠ (g 44).toNat) := by
    rw [eval_not, eval_cmpEq, decide_not]
    congr 1
    refine decide_eq_decide.mpr ?_
    show g 45 = g 44 ↔ _
    rw [h45]
    exact ⟨fun h ↦ by rw [← h, toNat_of_ofNat rfl (by omega)], fun h ↦ BitVec.eq_of_toNat_eq (by rw [toNat_of_ofNat rfl (by omega), h])⟩
  have hsm : ∀ {st' : MachineState} {S : SState} {lim : List (Nat × Nat × Nat)}, Match (next2.envAt k g st.data) S st'.data → writesWithin S lim = true →
      (∀ l ∈ lim, l.1 = 0 ∧ l.2.2 ≤ 328) → ∀ q, ¬ InRange c.base (frameSize + 8) q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun hm hw hl q hq ↦ frame_same hA (mA := []) rfl hC.bg hm hw hl hq
  have hblk := ids_blk hI
  have hfl : ∀ st' : MachineState, ∀ {S : SState}, Match (next2.envAt k g st.data) S st'.data → writesWithin S lim0 = true →
      Cm c cur g st'.data t hs (h.blocks ++ idsBlk (g 43) (g 44).toNat) := fun st' S hm hw ↦
    hC.frame he hm.df (hm.kept_ro hA.at2.wf) (fun _ _ ↦ rfl) rfl rfl rfl (hsm hm hw (by decide))
  have hσ : ∀ j < 49, gOf σEnd2 (next2.envAt k g st.data) j = g j := fun j hj ↦ gOf_lt (m := 49) (by decide) hj _
  have hone : (g 34).setWidth 32 = 1#32 → R = r + 1 ∧ More c t g 35 p names ids pr := fun h1 ↦
    ⟨by rw [hRr, h1]; rfl, (hR.resolve_left fun h ↦ absurd (h.1.symm.trans h1) (by decide)).2⟩
  refine .runs (hA.walk hp wNext2 ⟨trivial, trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_),
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_),
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_),
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), trivial⟩)
  · have hne := of_decide_eq_true (h1.symm.trans hc.2.1)
    have h0 := of_decide_eq_true (hmask.symm.trans hc.1)
    have hw := edgeOk2_within ok_next2.1
    refine hEnd m (by omega) cur _ st' (at_freed (hs := hs) he hA hm hpc ok_next2.1 (fun j hj ↦ hσ j (by omega)) (hn := h.hn) (ih := ⟨g 44, g 43⟩) ?_
      (end2 he hA hC hN hI h45 hR (by simp) hne hm hw) h29)
    have := hfl st' hm hw
    rw [hblk]
    simpa [NumHeap.blocks, HashTable.block, h0] using this
  · have h0 := of_decide_eq_false (hmask.symm.trans hc.2.1)
    obtain ⟨m1, m2, -⟩ := hnum.2 h0
    exact absurd ((size_eval lm m1 m2).symm.trans hc.1) (by decide)
  · have hne := of_decide_eq_true (h1.symm.trans hc.2.2.1)
    have h0 := of_decide_eq_false (hmask.symm.trans hc.2.1)
    obtain ⟨m1, m2, m3, m4, m5⟩ := hnum.2 h0
    have hw := callOk2_within ok_next2.2.1
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine go_free (hs := hs) (h := h) (ih := ⟨g 44, g 43⟩) he hbud hA rfl hC.bg hm hpc.1 hpc.2 ok_next2.2.1 (fun j hj ↦ hσ j (by omega))
      (b := tblBlk h.ctrl h.t.mask) ?_ ?_ ?_ (end2 he hA hC hN hI h45 hR (by simp) hne hm hw) h29 fun cur' g' st2 h ↦ hEnd m (by omega) cur' g' st2 h
    · refine (hm.regs .rsp _ call_free.2.1).trans ?_
      show (next2.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [b0]
      exact BitVec.add_zero _
    · exact (hm.regs .rdi _ call_free.2.2).trans (block_eval lm lc m2 m3)
    · have := hfl st' hm hw
      rw [hblk]
      simpa [NumHeap.blocks, m4] using this
  · have h34 := Classical.not_not.mp (of_decide_eq_false (h1.symm.trans hc.2.1))
    have hne := of_decide_eq_true (hful.symm.trans hc.1)
    obtain ⟨hr1, hM⟩ := hone h34
    exact hStore r hr1 _ st' (to_store2 he hA hC h29 hN hrl hI h45 hM hne hm hpc)
  · have hc1 := hc.1
    simp only at hc1
    rw [eval_not, h256] at hc1
    exact absurd hc1 (by decide)
  · have h34 := Classical.not_not.mp (of_decide_eq_false (h1.symm.trans hc.2.2.2.1))
    have hf := Classical.not_not.mp (of_decide_eq_false (hful.symm.trans hc.2.2.1))
    obtain ⟨hr1, hM⟩ := hone h34
    exact hHint r hr1 _ st' (to_hint2 he hA hC h29 hN hrl hI h45 hM hf hm hpc ok_next2.2.2.2.1 (by decide) (Nat.le_add_left 1 _))
  · have h34 := Classical.not_not.mp (of_decide_eq_false (h1.symm.trans hc.2.2.2.1))
    have hf := Classical.not_not.mp (of_decide_eq_false (hful.symm.trans hc.2.2.1))
    obtain ⟨n, n1, n2⟩ := hfr.2 (of_decide_eq_false (h240.symm.trans hc.2.1))
    obtain ⟨hr1, hM⟩ := hone h34
    refine hHint r hr1 _ st' (to_hint2 he hA hC h29 hN hrl hI h45 hM hf hm hpc ok_next2.2.2.2.2 (by decide) ?_)
    have e50 : gOf σHint1 (next2.envAt k g st.data) 50 = BitVec.ofNat 64 (n + 1) := by
      show BinOp.apply .add .W64 ((cntT 240).eval (next2.envAt k g st.data)) (BitVec.ofNat 64 1) = _
      rw [show (cntT 240).eval (next2.envAt k g st.data) = _ from n2, add64, ← BitVec.ofNat_add]
    rw [e50, BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le _ _) (by omega)
  · exact absurd (h256.symm.trans hc.1) (by decide)

/-- **An id's store** (159 to 164). -/
theorem run_store (he : c.Entry) (hp : Placed code k) {r : Nat} (hA : c.x.At k cur store (P_store c t r cur) g st) :
    Eventually (c.x.tr rt cur) (fun st' ↦ ∃ g', c.x.At k cur loop (P_loop c t r cur) g' st') st := by
  obtain ⟨hs, h, names, pr, p, ids, hC, h29, hN, hrl, hI, h45, ⟨v, v1, v2⟩, hlt, h46⟩ := hA.at2.p
  refine hA.walk hp wStore ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨gOf σStored (store.envAt k g st.data), ?_⟩, trivial⟩
  have hw := edgeOk2_within ok_store
  have hvl : v < 2 ^ 32 := v2.val he v (by simp)
  have hcl := (g 44).isLt
  obtain ⟨hd, hCm, hrh, hfo⟩ := id_leaf he hA (gh := 46) rfl hC hlt h46 hm hw (by decide)
  have hσ : ∀ j < 45, gOf σStored (store.envAt k g st.data) j = g j := fun j hj ↦ gOf_lt (m := 45) (by decide) hj _
  have hC2 := hCm (gOf σStored (store.envAt k g st.data)) fun j hj ↦ hσ j (by omega)
  have hmi : (g 43, 4 * (g 44).toNat) ∈ cur := hC.perm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hN2 : NumS c st'.data.dmem 200 h names pr p := hN.agree he
    (fun b hb ↦ (hC.held.own b (hC.perm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hb)))).2.1)
    (fun a n ha ↦ hfo a n (by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ha
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega) fun l hl e ↦ by
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ha
        simp only [limT, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · exact .inl (by simp only; omega)
        · simp only; omega
        · exact absurd e (by decide))
    (fun q hq ↦ hrh q (.inl hq)) fun q hq ↦ hrh q (.inr hq)
  have hid : WordAt st'.data.dmem (g 43 + BitVec.ofNat 64 (4 * ids.length)) 4 v := by
    have hr6 := win_at (B := store) (more := [(46, 4)]) rfl g k st.data 0 rfl
    rw [h46] at hr6
    have := word_write hm hr6 (o := 0) (n := 4) (by decide) mem_store (x := v) (by
      show (UnOp.apply .trunc .W32 (g 51)).toNat = v
      simp only [UnOp.apply, toNat_ext, toNat_low, Width.bits]
      have := congrArg BitVec.toNat v1
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvl] at this
      rw [this]) hvl
    rwa [BitVec.add_zero] at this
  have hids := ids_push hI hlt (hC.held.own _ hmi).2.1 hid fun q hq hq' ↦ hd q (off_frame he hC.held (.inr (.inr ⟨_, hmi, hq⟩))) hq'
  refine step0 (B := loop) he rfl (by decide) rfl rfl hA hm hpc ok_store hC2.bg hC2.held.own ⟨hs, h, names, pr, p, ids ++ [v],
    by rw [hσ 43 (by decide), hσ 44 (by decide)]; exact hC2, (hσ _ (by decide)).trans h29, hN2, hrl, by rw [hσ 43 (by decide), hσ 44 (by decide)]; exact hids, ?_, v2⟩
  show BinOp.apply .add .W64 (g 45) (BitVec.ofNat 64 1) = _
  rw [h45, add64, ← BitVec.ofNat_add, List.length_append, List.length_singleton]

/-- **The new capacity** (198 to 212): more than the old one. -/
theorem run_hint2 (he : c.Entry) (hp : Placed code k) {r : Nat} (hA : c.x.At k cur hint2 (P_hint2 c t r cur) g st) :
    Eventually (c.x.tr rt cur) (fun st' ↦ ∃ g', c.x.At k cur grow (P_grow c t r cur) g' st') st := by
  obtain ⟨hs, h, names, pr, p, ids, hC, h29, hN, hrl, hI, h45, ⟨v, v1, v2⟩, hf, h50⟩ := hA.at2.p
  have hlt := (v2.inv he).1
  rw [List.length_append, List.length_singleton] at hlt
  have hM := max_eval (E := hint2.envAt k g st.data) (a := (g 44).toNat) (b := (g 50).toNat) (by show g 44 = _; simp) (by show g 50 = _; simp) (by omega) (by omega)
  have hcg := cap_eval hM (by omega)
  have h5 := five_eval hM (by omega)
  have hpos := hI.pos
  have go : ∀ {st' : MachineState} {S : SState} {σ : List (Nat × Sym)} {K : Nat}, Match (hint2.envAt k g st.data) S st'.data → st'.pc = Host.addrOf (k + grow.i) →
      edgeOk2 σ hint2 grow 6 S limR = true → (∀ q ∈ σ, 54 ≤ q.1) → gOf σ (hint2.envAt k g st.data) 54 = BitVec.ofNat 64 K → (g 44).toNat < K → K < 2 ^ 34 →
      Eventually (c.x.tr rt cur) (fun st' ↦ ∃ g', c.x.At k cur grow (P_grow c t r cur) g' st') st' := fun {st' S σ K} hm hpc hok hσ h54 hK1 hK2 ↦ by
    have hw := edgeOk2_within hok
    have hg : ∀ j < 54, gOf σ (hint2.envAt k g st.data) j = g j := fun j hj ↦ gOf_lt hσ hj _
    have hsm : ∀ q, ¬ InRange c.base (frameSize + 8) q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
      frame_same hA (mA := []) rfl hC.bg hm hw (by decide) hq
    have hC' := hC.frame he (g' := gOf σ (hint2.envAt k g st.data)) hm.df (hm.kept_ro hA.at2.wf) (fun j hj ↦ hg j (by omega)) (hg _ (by decide))
      (hg _ (by decide)) (hg _ (by decide)) hsm
    refine .done _ ⟨_, step0 (B := grow) he rfl (by decide) rfl rfl hA hm hpc hok hC'.bg hC'.held.own
      ⟨hs, h, names, pr, p, ids, by rw [hg 43 (by decide), hg 44 (by decide)]; exact hC', (hg _ (by decide)).trans h29,
        hN.leaf he hA rfl hC hm hw (by decide) (by decide), hrl, by rw [hg 43 (by decide), hg 44 (by decide)]; exact hI.frame he hC hsm,
        (hg _ (by decide)).trans h45, ⟨v, (congrArg (BitVec.setWidth 32) (hg 35 (by decide))).trans v1, v2⟩, by rw [hg 44 (by decide)]; exact hf, ?_, ?_⟩⟩
    · rw [hg 44 (by decide), h54, toNat_of_ofNat rfl (by omega)]; exact hK1
    · rw [h54, toNat_of_ofNat rfl (by omega)]; exact hK2
  refine hA.walk hp wHint2 ⟨rfl, trivial, rfl, trivial, trivial⟩ ⟨fun st' ⟨_, hc, _⟩ ↦ absurd (hcg.symm.trans hc.1) (by decide), fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st' ⟨_, hc, _⟩ ↦ absurd (hcg.symm.trans hc.1) (by decide), fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h5' := of_decide_eq_true (h5.symm.trans hc.2.1)
    exact go hm hpc ok_hint2.1 (by decide) hM (by omega) (by omega)
  · have h5' := of_decide_eq_false (h5.symm.trans hc.2.1)
    exact go (K := 4) hm hpc ok_hint2.2 (by decide) rfl (by omega) (by decide)

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
