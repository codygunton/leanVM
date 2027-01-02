module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Step
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The loop over the tables' messages (1331 to 2931): the state inside a turn

- `msgsAt_wait`, `msgsAt_act`: the messages' sum, the tables and the waiting sum after one more table.
- `Turn`: what the loop keeps while it works at table `i`; the tables are `ts` then, and the thread holds the blocks `xb` besides. `MsgCut.turn`: from the head of the loop.
- `Turn.stay`: `Turn` across a step that leaves the tables. `Turn.touch`: across one that writes the record of table `i`, whose blocks may change.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- Table `i` before the round. -/
abbrev tab (d : Driver) (i : Nat) : Table := d.tables.getD i default

/-- What `Table::message` gives for table `i`: the message, the table after it, and its part of the waiting sum. -/
abbrev taken (a : TableArgs) (r i : Nat) (d : Driver) : (E × E) × Table × E := (tab d i).message d.eqr (varAt a r) (a.zeta.getD (varAt a r) 0) 0

/-- The tables of the loop, the first `i` with their messages taken. -/
abbrev tabsAt (a : TableArgs) (r i : Nat) (d : Driver) : List Table := (msgsAt a r i d).2.1 ++ d.tables.drop i

/-- **What the loop keeps at table `i`**: the tables are `ts`, the sum of the waiting tables is `w`, the quadratic coefficient so far is `q`; the thread holds the blocks `xb` besides. -/
structure Turn [Kraken.Labels] (c : TCall) (r i : Nat) (xb : List (BitVec 64 × Nat)) (ts : List Table) (w q : E) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  lt : i < 6
  run : transcriptRun (driverAt c.a r) c.a.ps.sponge = some (d, sp, bytes)
  body : Body c σ' lines (P.blocks c.a.n ++ xb) sp bytes pv m
  words0 : Words0 c m
  words1 : Words1 c P m
  words2 : Words2 c m
  tables : TablesAt m.dmem P.tables c.a P.bufs (fun _ ↦ rowsAt c.a r) ts
  six : ts.length = 6
  eqr : EqrAt c P d.eqr m
  chi : Statement.Bus.EsAt m.dmem P.chi d.chi
  words : RoundWords c r m
  triple : FW c m 576 (3 * varAt c.a r)
  sums : Sums c d.k d.claim w m
  claimHi : FW c m 256 (F192.ofE d.claim).c2.toNat
  quadratic : LowAt m.dmem (tf c.m0 1664) q

/-- **The registers of the loop that the code puts into the frame** while it takes a message: the high limb of the challenges' product, and the endpoint so far with both high limbs. -/
structure Saved (c : TCall) (r i : Nat) (d : Driver) (m : MachineData) : Prop where
  k : FW c m 224 (F192.ofE d.k).c2.toNat
  endpoint : LowAt m.dmem (tf c.m0 384) (msgsAt c.a r i d).1.1
  highs : FW c m 480 (F192.ofE (msgsAt c.a r i d).1.1).c2.toNat ∧ FW c m 488 (F192.ofE (msgsAt c.a r i d).1.2).c2.toNat

/-- The step's ranges `L` are clear of what `Turn` has in the frame. -/
def turnClear (L : List (Nat × Nat)) : Bool :=
  clearAll L [632, 440, 1936] && clearAll L [1344, 1352, 1360, 1280, 1288, 312, 1264, 1904] && clearAll L [88, 1912, 1920] && clearAll L [1712, 672] && clearAll L [1296] && clearAll L [152, 536, 680, 1944, 1928] &&
    clearAll L [576, 256, 1272, 1888, 1896, 192, 200, 1872, 1880]

/-- The blocks with those of table `i` replaced by `b`. -/
abbrev Ptrs.put (P : Ptrs) (i : Nat) (b : TableBufs) : Ptrs := { P with bufs := P.bufs.set i b }

end

public section

/-! ## The model -/

section
variable {a : TableArgs} {r i : Nat} {d : Driver}

theorem drop_cons (h : i < d.tables.length) : d.tables.drop i = tab d i :: d.tables.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons h]
  exact congrArg (· :: _) (List.getElem_eq_getD _)

theorem take_snoc (h : i < d.tables.length) : d.tables.take (i + 1) = d.tables.take i ++ [tab d i] := by
  rw [List.take_succ_eq_append_getElem h]
  exact congrArg (d.tables.take i ++ [·]) (List.getElem_eq_getD _)

theorem msgsAt_len (h : i ≤ d.tables.length) : (msgsAt a r i d).2.1.length = i := by
  unfold msgsAt
  rw [messages_eq]
  simp only [List.length_map, List.length_take]
  omega

theorem tabsAt_len (h : i ≤ d.tables.length) : (tabsAt a r i d).length = d.tables.length := by
  rw [List.length_append, msgsAt_len h, List.length_drop]
  omega

/-- Table `i` is as before the round. -/
theorem tabsAt_get (h : i < d.tables.length) : (tabsAt a r i d).getD i default = tab d i := by
  have hl := msgsAt_len (a := a) (r := r) h.le
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self, drop_cons h]
  rfl

theorem set_mid {α : Type} (x y : α) (u v : List α) : (u ++ x :: v).set u.length y = u ++ y :: v := by
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]
  rfl

/-- **A waiting table** gives nothing. -/
theorem msgsAt_wait (h : i < d.tables.length) (hw : (tab d i).tau ≤ varAt a r) :
    (msgsAt a r (i + 1) d).1 = (msgsAt a r i d).1 ∧ tabsAt a r (i + 1) d = tabsAt a r i d ∧ (msgsAt a r (i + 1) d).2.2 = (msgsAt a r i d).2.2 := by
  have hn := Nat.not_lt.mpr hw
  have e : (msgsAt a r (i + 1) d).2.1 = (msgsAt a r i d).2.1 ++ [tab d i] := by
    unfold msgsAt
    simp only [messages_eq, take_snoc h, List.map_append, List.map_cons, List.map_nil, hn, ite_false]
  refine ⟨?_, by unfold tabsAt; rw [e, List.append_assoc, drop_cons h]; rfl, ?_⟩ <;> unfold msgsAt <;>
    simp only [messages_eq, take_snoc h, List.map_append, List.map_cons, List.map_nil, hn, ite_false, List.sum_append, List.sum_cons, List.sum_nil, add_zero]

/-- **An active table** gives its weighted message. -/
theorem msgsAt_act (h : i < d.tables.length) (hw : varAt a r < (tab d i).tau) :
    (msgsAt a r (i + 1) d).1.1 = (msgsAt a r i d).1.1 + (tab d i).weight * (taken a r i d).1.1 ∧ (msgsAt a r (i + 1) d).1.2 = (msgsAt a r i d).1.2 + (tab d i).weight * (taken a r i d).1.2 ∧
      tabsAt a r (i + 1) d = (tabsAt a r i d).set i (taken a r i d).2.1 ∧ (msgsAt a r (i + 1) d).2.2 = (msgsAt a r i d).2.2 + (taken a r i d).2.2 := by
  have e : (msgsAt a r (i + 1) d).2.1 = (msgsAt a r i d).2.1 ++ [(taken a r i d).2.1] := by
    unfold msgsAt
    simp only [messages_eq, take_snoc h, List.map_append, List.map_cons, List.map_nil, hw, ite_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold msgsAt
    simp only [messages_eq, take_snoc h, List.map_append, List.map_cons, List.map_nil, hw, ite_true, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
  · unfold msgsAt
    simp only [messages_eq, take_snoc h, List.map_append, List.map_cons, List.map_nil, hw, ite_true, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
  · unfold tabsAt
    rw [e, List.append_assoc, drop_cons h]
    have := set_mid (tab d i) (taken a r i d).2.1 (msgsAt a r i d).2.1 (d.tables.drop (i + 1))
    rw [msgsAt_len h.le] at this
    exact this.symm
  · unfold msgsAt
    simp only [messages_eq, take_snoc h, List.map_append, List.map_cons, List.map_nil, hw, ite_true, List.sum_append, List.sum_cons, List.sum_nil, add_zero, add_assoc]

/-- After all tables it is the round's message. -/
theorem msgsAt_all (h : d.tables.length = 6) : msgsAt a r 6 d = roundMsg a.zeta (varAt a r) d := by
  unfold msgsAt roundMsg
  rw [List.take_of_length_le h.le]

end

/-! ## The state -/

section
variable [Host] {c : TCall} {r i : Nat} {xb xb' : List (BitVec 64 × Nat)} {ts : List Table} {w q : E} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge} {bytes : List UInt8}
  {pv : VecHdr} {m m' : MachineData} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)}

/-- **From the head of the loop.** -/
theorem _root_.ProverAsm.Bus.X64.Table.Prove.MsgCut.turn (he : Entry c) (h : MsgCut c r i σ' lines P d sp bytes pv m) (hi : i < 6) :
    Turn c r i [] (tabsAt c.a r i d) (msgsAt c.a r i d).2.2 (msgsAt c.a r i d).1.2 σ' lines P d sp bytes pv m := by
  have R := h.rounds
  have h6 := (he.sizes h.words.lt.le h.run).1
  exact ⟨hi, h.run, (List.append_nil (P.blocks c.a.n)).symm ▸ R.body, R.words0, R.words1, R.words2, R.tables, (tabsAt_len (by omega)).trans h6, R.eqr, R.chi, h.words, h.triple, h.sums, h.claimHi, h.quadratic⟩

theorem Turn.keptC (H : HomeC c) (h : Turn c r i xb ts w q σ' lines P d sp bytes pv m) : KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ xb ++ pv.block 1) m := h.body.keptC H

omit [Host] in
theorem Saved.stay (h : Saved c r i d m) (s : Stay c L bs m m') (hc : clearAll L [224, 384, 392, 480, 488] = true := by decide) : Saved c r i d m' := by
  have e : tf c.m0 384 + 8#64 = tf c.m0 392 := (gf_add c.m0 384 8).symm
  refine ⟨s.word hc (by decide) h.k, ⟨s.word hc (by decide) h.endpoint.1, ?_⟩, s.word hc (by decide) h.highs.1, s.word hc (by decide) h.highs.2⟩
  have := h.endpoint.2
  rw [e] at this ⊢
  exact s.word hc (by decide) this

/-- What the frame and the other blocks have, across a step that leaves them. -/
theorem Turn.base (he : Entry c) (H : HomeC c) (h : Turn c r i xb ts w q σ' lines P d sp bytes pv m) (s : Stay c L bs m m') {P' : Ptrs} {ts' : List Table} (hP : P' = { P with bufs := P'.bufs }) (h6 : ts'.length = 6)
    (hk : KeptC c (depth c.m0) σ'' lines' (P'.blocks c.a.n ++ xb' ++ pv.block 1) m') (hb : ∀ b ∈ [(P.eqr.1, 24 * P.eqr.2), (P.chi, 24 * c.a.n)].filter (fun r ↦ 0 < r.2) ++ pv.block 1, b ∈ bs)
    (hT : TablesAt m'.dmem P.tables c.a P'.bufs (fun _ ↦ rowsAt c.a r) ts') {q' : E} (hq : LowAt m'.dmem (tf c.m0 1664) q') (hc : turnClear L = true := by decide) : Turn c r i xb' ts' w q' σ'' lines' P' d sp bytes pv m' := by
  simp only [turnClear, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := hc
  have hch := (he.sizes h.words.lt.le h.run).2
  have W1 := h.words1.stay s c2
  have hl : ∀ {o : Nat} {x : E}, clearAll L [o, o + 8] = true → LowAt m.dmem (tf c.m0 o) x → LowAt m'.dmem (tf c.m0 o) x := fun hc hx ↦ low_stay hx s hc
  have cc : ∀ o ∈ [576, 256, 1272, 1888, 1896, 192, 200, 1872, 1880], ∀ o' ∈ [576, 256, 1272, 1888, 1896, 192, 200, 1872, 1880], clearAll L [o, o'] = true := fun o ho o' ho' ↦ by
    have := List.all_eq_true.mp c7
    exact List.all_eq_true.mpr fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact this _ ho
      · exact List.mem_singleton.mp hx ▸ this _ ho'
  have two : ∀ b ∈ [(P.eqr.1, 24 * P.eqr.2), (P.chi, 24 * c.a.n)], Same m.dmem m'.dmem b.1 b.2 := fun b hb' ↦
    same_filter (l := [(P.eqr.1, 24 * P.eqr.2), (P.chi, 24 * c.a.n)]) (fun b hx ↦ s.blocks.same (hb b (List.mem_append_left _ hx)) le_rfl) hb'
  obtain ⟨e1, e2, e3⟩ := h.eqr
  rw [hP] at hk ⊢
  refine ⟨h.lt, h.run, h.body.stay he H s hk fun b hx ↦ hb b (List.mem_append_right _ hx), h.words0.stay s c1, ⟨W1.tables, W1.eqr, W1.chi, W1.limit, W1.align⟩, h.words2.stay s c3 c4, hT, h6,
    ⟨s.word c5 (by decide) e1, e2, es_keep e3 ((two _ (.head _)).head (by rw [Array.length_toList]; exact Nat.mul_le_mul_left _ e2))⟩, es_keep h.chi ((two _ (.tail _ (.head _))).head (Nat.mul_le_mul_left _ hch.le)),
    h.words.stay s c6, s.word c7 (by decide) h.triple,
    ⟨hl (cc 1888 (by decide) 1896 (by decide)) h.sums.k, hl (cc 192 (by decide) 200 (by decide)) h.sums.claim, hl (cc 1872 (by decide) 1880 (by decide)) h.sums.waiting.1, s.word c7 (by decide) h.sums.waiting.2⟩,
    s.word c7 (by decide) h.claimHi, hq⟩

/-- **`Turn` across a step that leaves the tables**, as all blocks of before. -/
theorem Turn.stay (he : Entry c) (H : HomeC c) (h : Turn c r i xb ts w q σ' lines P d sp bytes pv m) (s : Stay c L bs m m') (hk : KeptC c (depth c.m0) σ'' lines' (P.blocks c.a.n ++ xb' ++ pv.block 1) m')
    (hb : ∀ b ∈ P.blocks c.a.n ++ pv.block 1, b ∈ bs) (hc : turnClear L = true := by decide) (hq : clearAll L [1664, 1672] = true := by decide) : Turn c r i xb' ts w q σ'' lines' P d sp bytes pv m' :=
  h.base he H s rfl h.six hk (fun b hx ↦ hb b ((List.mem_append.mp hx).elim (fun hx ↦ List.mem_append_left _ (List.mem_append_right _ hx)) (List.mem_append_right _)))
    (tables_stay h.tables h.six.le s fun b hx ↦ hb b (List.mem_append_left _ (List.mem_append_left _ hx))) (low_stay h.quadratic s hq) hc

/-- The table in its place. -/
theorem Turn.table (h : Turn c r i xb ts w q σ' lines P d sp bytes pv m) : TableAt m.dmem (recOf P i) (bufOf P i) (c.a.bufs.getD i default).slice (rowsAt c.a r) (ts.getD i default) ∧ P.bufs.length = 6 := by
  obtain ⟨h1, h2⟩ := h.tables
  have h6 := h.six
  have hi := h.lt
  have := h2 i (by omega)
  rw [List.getElem_eq_getD default] at this
  exact ⟨this, h1.trans h6⟩

omit [Host] in
theorem tables_mem : (P.tables, 6 * tableBytes) ∈ P.blocks c.a.n ++ xb ++ pv.block 1 := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.head _)))

omit [Host] in
theorem bufs_mem {t : Nat} (ht : t < P.bufs.length) {b : BitVec 64 × Nat} (hb : b ∈ (bufOf P t).blocks) : b ∈ P.blocks c.a.n ++ xb ++ pv.block 1 :=
  (List.mem_append.mp (Bind.bufs_mem (c := c) (pv := pv) ht hb)).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)

/-- **The record of table `i`** as a region. -/
theorem Turn.rec_seen (H : HomeC c) (h : Turn c r i xb ts w q σ' lines P d sp bytes pv m) : Seen c.S c.m0 m.dmem (recOf P i, tableBytes) ∧ ∀ q, InRange (recOf P i) tableBytes q → InRange P.tables (6 * tableBytes) q := by
  have hi := h.lt
  have hk := h.keptC H
  have hm := tables_mem (c := c) (P := P) (xb := xb) (pv := pv)
  have hw := (own_live hk hm).2.1
  unfold NoWrap at hw
  simp only [tableBytes] at hw
  have e : (recOf P i).toNat = P.tables.toNat + 224 * i := toNat_add_ofNat _ _ (by simp only [tableBytes]; omega)
  refine ⟨(own_seen H hk hm).part (o := tableBytes * i) (k := tableBytes) (by simp only [tableBytes]; omega) (by decide), fun q hq ↦ ?_⟩
  rw [inRange_iff (by rw [e]; simp only [tableBytes]; omega), e] at hq
  simp only [tableBytes] at hq
  exact (inRange_iff (by simp only [tableBytes]; omega)).mpr (by simp only [tableBytes]; omega)

/-- **`Turn` across a step that writes the record of table `i`.** `hT` is the table after it, in the blocks `b`. -/
theorem Turn.touch (he : Entry c) (H : HomeC c) (h : Turn c r i xb ts w q σ' lines P d sp bytes pv m) {b : TableBufs} {T : Table} (hbp : reg m' .rbp = reg m .rbp) (hf : FrSame c.m0 L m.dmem m'.dmem)
    (hs : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ InRange (recOf P i) tableBytes q → m'.dmem.get? q = m.dmem.get? q) (hk : KeptC c (depth c.m0) σ'' lines' ((Ptrs.put P i b).blocks c.a.n ++ xb' ++ pv.block 1) m')
    (hT : TableAt m'.dmem (recOf P i) b (c.a.bufs.getD i default).slice (rowsAt c.a r) T) (hc : turnClear L = true := by decide) (hq : clearAll L [1664, 1672] = true := by decide) : Turn c r i xb' (ts.set i T) w q σ'' lines' (Ptrs.put P i b) d sp bytes pv m' := by
  have k0 := h.keptC H
  have hnd := own_nodup k0
  have hnP := (List.nodup_append.mp (List.nodup_append.mp hnd).1).1
  have hnT := List.nodup_cons.mp (List.nodup_append.mp hnP).1
  obtain ⟨-, r2⟩ := h.rec_seen H
  obtain ⟨-, hbl⟩ := h.table
  have h6 := h.six
  have hw := (own_live k0 (tables_mem (c := c) (P := P) (xb := xb) (pv := pv))).2.1
  unfold NoWrap at hw
  simp only [tableBytes] at hw
  have hi := h.lt
  have er : ∀ t < 6, (recOf P t).toNat = P.tables.toNat + 224 * t := fun t ht ↦ toNat_add_ofNat _ _ (by simp only [tableBytes]; omega)
  -- Every held block but the records' is as it was.
  have keep : ∀ x ∈ P.blocks c.a.n ++ xb ++ pv.block 1, x ≠ (P.tables, 6 * tableBytes) → ∀ q, InRange x.1 x.2 q → m'.dmem.get? q = m.dmem.get? q := fun x hx hne q hq ↦
    hs q (k0.own_stk H hx hq) fun hq' ↦ hne (own_eq k0 hx tables_mem hq (r2 q hq'))
  have tails : ∀ x ∈ [(P.eqr.1, 24 * P.eqr.2), (P.chi, 24 * c.a.n)].filter (fun r ↦ 0 < r.2) ++ pv.block 1, x ∈ P.blocks c.a.n ++ xb ++ pv.block 1 ∧ x ≠ (P.tables, 6 * tableBytes) := fun x hx ↦
    (List.mem_append.mp hx).elim (fun hx ↦ ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)), fun e ↦ (List.nodup_append.mp hnP).2.2 _ (.head _) _ hx e.symm⟩)
      fun hx ↦ ⟨List.mem_append_right _ hx, fun e ↦ (List.nodup_append.mp hnd).2.2 _ (List.mem_append_left _ (List.mem_append_left _ (.head _))) _ hx e.symm⟩
  have s : Stay c L ([(P.eqr.1, 24 * P.eqr.2), (P.chi, 24 * c.a.n)].filter (fun r ↦ 0 < r.2) ++ pv.block 1) m m' :=
    ⟨hbp, hf, fun x hx q hq ↦ keep x (tails x hx).1 (tails x hx).2 q hq, fun q hq ↦ hs q (fun hx ↦ H.stk_blocks hx (inl_reg hq)) fun hx ↦ k0.own_rw H tables_mem (r2 q hx) hq⟩
  refine h.base he H s rfl (by rw [List.length_set]; exact h6) hk (fun _ h ↦ h) ⟨by rw [List.length_set, List.length_set]; exact h.tables.1, fun t ht ↦ ?_⟩ (low_stay h.quadratic s hq) hc
  rw [List.length_set, h6] at ht
  have eb : ∀ b', (P.bufs.set i b').getD t default = if i = t then b' else bufOf P t := fun b' ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set]
    split
    · rw [ite_eq_left (by omega)]; rfl
    · rfl
  rw [eb, List.getElem_set]
  split
  · subst_vars
    exact hT
  rename_i hne
  refine (h.tables.2 t (by omega)).keep (Same.of_range fun q hq ↦ ?_) fun x hx ↦ Same.of_range fun q hq ↦ keep x (bufs_mem (hbl.symm ▸ ht) hx) (fun e ↦ ?_) q hq
  · have hq' := hq
    rw [inRange_iff (by rw [er t ht]; simp only [tableBytes]; omega), er t ht] at hq
    simp only [tableBytes] at hq
    have hin : InRange P.tables (6 * tableBytes) q := (inRange_iff (by simp only [tableBytes]; omega)).mpr (by simp only [tableBytes]; omega)
    refine hs q (k0.own_stk H tables_mem hin) fun hx ↦ ?_
    rw [inRange_iff (by rw [er i hi]; simp only [tableBytes]; omega), er i hi] at hx
    simp only [tableBytes] at hx
    omega
  · refine hnT.1 (e ▸ List.mem_flatMap.mpr ⟨_, ?_, hx⟩)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hbl.symm ▸ ht)]
    exact List.getElem_mem _

/-- The blocks of table `i` are as they were, across such a step. -/
theorem Turn.keep_bufs (H : HomeC c) (h : Turn c r i xb ts w q σ' lines P d sp bytes pv m) (hs : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ InRange (recOf P i) tableBytes q → m'.dmem.get? q = m.dmem.get? q) :
    ∀ x ∈ (bufOf P i).blocks, Same m.dmem m'.dmem x.1 x.2 := fun x hx ↦ Same.of_range fun q hq ↦ by
  have k0 := h.keptC H
  have hib : i < P.bufs.length := h.table.2.symm ▸ h.lt
  have hm := bufs_mem (c := c) (xb := xb) (pv := pv) hib hx
  refine hs q (k0.own_stk H hm hq) fun hq' ↦ ?_
  have e := own_eq k0 hm tables_mem hq ((h.rec_seen H).2 q hq')
  refine (List.nodup_cons.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (own_nodup k0)).1).1).1).1 (e ▸ List.mem_flatMap.mpr ⟨_, ?_, hx⟩)
  rw [bufOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hib]
  exact List.getElem_mem _

omit [Host] in
theorem put_self (hb : P.bufs.length = 6) (hi : i < 6) : Ptrs.put P i (bufOf P i) = P := by
  unfold Ptrs.put bufOf
  rw [← List.getElem_eq_getD (h := by omega), List.set_getElem_self]

end

end

#guard_axioms Turn.touch
#guard_axioms Turn.stay
#guard_axioms msgsAt_act

end ProverAsm.Bus.X64.Table.Prove.Msg
