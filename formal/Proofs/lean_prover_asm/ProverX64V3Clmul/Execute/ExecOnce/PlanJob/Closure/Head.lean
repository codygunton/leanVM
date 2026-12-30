module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.NextCall

/-!
# `Plan::new::{closure#0}` (x86-64): a task's start

- `P_task` to `P_iter`: the cuts' facts. `at_task`: into a task. `run_task`: from its start (19) to the iterator (38).
- `state_new`: the numbering's empty state and the iterator over the task's lists. `go_iter`: the first call of `next`.
- `P1`: the facts of phase one, the iterator at 96, `r` hints left.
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
variable [Kraken.Labels] (c : CC) (t : Nat)

/-- At a task's start. -/
def P_task (cur : List Region) (g : Nat → BitVec 64) (d : MachineData) : Prop := ∃ hs, Cm c cur g d t hs [] ∧ g 23 = c.e.cap + 8#64

/-- Past the captures. -/
def P_caps (cur : List Region) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ hs, Cm c cur g d t hs [] ∧ g 23 = c.e.cap + 8#64 ∧ g 24 = c.e.outp ∧ g 25 = c.e.lp

/-- At the lists' `Vec`. -/
def P_lists (cur : List Region) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ hs, Cm c cur g d t hs [] ∧ g 28 = c.e.vec ∧ g 29 = c.e.slots ∧ g 26 = c.e.vec + 8#64 ∧ g 27 = c.e.vec + 16#64

/-- The task's lists' end. -/
abbrev taskHi : Nat := min (listsPerTask * t + listsPerTask) c.e.n

/-- Before the iterator. -/
def P_iter (cur : List Region) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ hs, Cm c cur g d t hs [] ∧ g 29 = c.e.slots ∧ g 30 = BitVec.ofNat 64 (taskHi c t) ∧ g 31 = c.e.lists

/-- **Phase one** after `next`: the numbering's state, the iterator at 96, `r` hints left, and the task's other blocks `extra`; `ex` the cut's
own facts. -/
def P1 (extra : (Nat → BitVec 64) → List Region) (ex : (Nat → BitVec 64) → IterPos → List (String × Nat) → Bool → Prop) (r : Nat) (cur : List Region)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ hs h names pr p, Cm c cur g d t hs (h.blocks ++ extra g) ∧ g 29 = c.e.slots ∧ NumS c d.dmem 96 h names pr p ∧ (p.rem c.ls).length = r ∧
    ex g p names pr

end

/-- The empty table. -/
def noTbl : HashTable.RawTable String Nat := ⟨0, 0, 0, fun _ ↦ HashTable.ctrlEmpty, fun _ ↦ "", fun _ ↦ 0⟩

end

public section

theorem noTbl_rep : noTbl.Rep strFoldHash (nameMap []) where
  pow2 := ⟨0, rfl⟩
  small := .inl rfl
  empty := fun _ ↦ ⟨rfl, rfl, fun _ _ ↦ rfl⟩
  ctrlOk := fun _ _ ↦ .inl rfl
  mirror := fun j _ ↦ by simp [HashTable.RawTable.trail, noTbl]
  full := fun _ _ h ↦ by simp [noTbl, HashTable.RawTable.Full, HashTable.ctrlEmpty] at h
  h2Ok := fun _ _ h ↦ by simp [noTbl, HashTable.RawTable.Full, HashTable.ctrlEmpty] at h
  uniq := fun _ _ _ _ h ↦ by simp [noTbl, HashTable.RawTable.Full, HashTable.ctrlEmpty] at h
  reach := fun _ _ h ↦ by simp [nameMap] at h
  items := rfl
  growth := rfl

section
variable [Kraken.Labels] {c : CC} {t : Nat}

/-- **The task's lists.** -/
theorem task_num (he : c.Entry) (hi : t < c.stop) : listsPerTask * t < c.e.n ∧ c.e.n < 2 ^ 59 ∧ listsPerTask * t ≤ taskHi c t ∧ taskHi c t ≤ c.e.n ∧
    c.e.n = c.ls.length := by
  have h1 := he.tasks
  obtain ⟨h2, h3, h5, -⟩ := he.lists
  have h6 : 0 < c.e.lists.toNat := Nat.pos_of_ne_zero fun h ↦ h5 (BitVec.eq_of_toNat_eq h)
  have e : listsPerTask = 1024 := rfl
  have h4 : c.e.tasks = (c.e.n + 1024 - 1) / 1024 := rfl
  unfold NoWrap at h3
  unfold taskHi
  rw [e]
  refine ⟨by omega, by omega, by omega, by omega, h2⟩

/-- **A word that the closure reads.** -/
theorem word_rd (he : c.Entry) {w : BitVec 64 × Nat} (hw : w ∈ c.e.words) {d : DataMem} (hd : ∀ q, c.R q ∨ HeapGot q → d.get? q = c.m0.dmem.get? q) :
    WordAt d w.1 8 w.2 ∧ NoWrap w.1 8 ∧ ReadsIn c.R w.1 8 := by
  obtain ⟨h1, h2, h3⟩ := he.words w hw
  exact ⟨word_agree h1 fun q hq ↦ hd q (.inl (by obtain ⟨i, hi, rfl⟩ := at_off hq; exact h3 i hi)), h2, h3⟩

theorem ult_eval {E : Env} {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y) (hx : x < 2 ^ 64)
    (hy : y < 2 ^ 64) : (SBool.cmp .ult .W64 a b).eval E = decide (x < y) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, BitVec.ult_iff_lt, BitVec.lt_def, decide_eq_true_eq, toNat_of_ofNat ha hx, toNat_of_ofNat hb hy]

theorem shl_eval {E : Env} {a : Sym} {x s : Nat} (h : a.eval E = BitVec.ofNat 64 x) (hs : s < 64) (hx : x * 2 ^ s < 2 ^ 64) :
    (Sym.bin .shl .W64 a (.lit s)).eval E = BitVec.ofNat 64 (x * 2 ^ s) := by
  have hx' : x < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right x (Nat.pos_of_ne_zero (by simp))) hx
  show BinOp.apply .shl .W64 (a.eval E) (BitVec.ofNat 64 s) = _
  rw [h]
  apply BitVec.eq_of_toNat_eq
  have hc : shiftCount Width.W64 (BitVec.ofNat 64 s) = s := by
    have h : ∀ s < 64, shiftCount Width.W64 (BitVec.ofNat 64 s) = s := by decide
    exact h s hs
  simp only [BinOp.apply, low_W64, ext_W64, hc]
  show ((BitVec.ofNat 64 x) <<< s).toNat = _
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx', Nat.shiftLeft_eq]

/-- An iterator's word written by a leaf. -/
theorem words_at {E : Env} {S : SState} {m : MachineData} (hm : Match E S m) {b : BitVec 64} (hb : E.regions[0]? = some (b, 328)) {o : Nat} {v : List Sym}
    (hw : wordsAt o v S.mem = true) {i : Nat} (hi : i < v.length) (ho : o + 8 * i + 8 ≤ 328) {x : BitVec 64} (hx : v[i].eval E = x) :
    WordAt m.dmem (b + BitVec.ofNat 64 (o + 8 * i)) 8 x.toNat := by
  refine word_write hm hb ho (v := v[i]) (fun l hl ↦ ?_) (by rw [hx]) x.isLt
  simp only [wordsAt, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hw
  have := hw i hi l hl
  rwa [List.getElem?_eq_getElem hi] at this

end

section
variable [Host] {c : CC} {k : Nat} {rt : Runtime} {tb : BitVec 64} {stop : MachineState → Prop} {cur : List Region} {g : Nat → BitVec 64}
  {st st' : MachineState} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {t : Nat}

/-- **Such a word as a window.** -/
theorem win_word (he : c.Entry) {B : Cut2} {r : Nat} {w : BitVec 64 × Nat} (hw : w ∈ c.e.words) {d : DataMem}
    (hd : ∀ q, c.R q ∨ HeapGot q → d.get? q = c.m0.dmem.get? q) (hro : r ∈ B.ro) (hbo : r ∉ B.born) :
    c.x.Win cur B r w.1 8 ∧ Mapped d w.1 8 ∧ NoWrap w.1 8 ∧ 0 < 8 := by
  obtain ⟨h1, h2, h3⟩ := word_rd he hw hd
  exact ⟨win_ro he h2 (by decide) h3 hro hbo, h1.1, h2, by decide⟩

/-- **Into a task.** -/
theorem at_task (he : c.Entry) (hA : c.x.At k cur A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + task.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A task 6 S lim = true)
    {hs : Nat → PartHdr} (hC : Cm c cur (gOf σ (A.envAt k g st.data)) st'.data t hs []) (h23 : gOf σ (A.envAt k g st.data) 23 = c.e.cap + 8#64) :
    c.x.At k cur task (P_task c t cur) (gOf σ (A.envAt k g st.data)) st' := by
  have w1 := win_word (cur := cur) (B := task) (r := 6) he (w := (c.e.cap, c.e.outp.toNat)) (by simp [PlanEnv.words]) hC.ro (by decide) (by decide)
  have w2 := win_word (cur := cur) (B := task) (r := 7) he (w := (c.e.cap + 8#64, c.e.lp.toNat)) (by simp [PlanEnv.words]) hC.ro (by decide) (by decide)
  refine stepN (B := task) (mB := [(22, 8), (23, 8)]) he rfl (by decide) rfl hA hm hpc hok hC.bg hC.held.own (fun j gh n h ↦ ?_)
    (fun j j2 _ gh n gh2 n2 h h2 hr ↦ ?_) (fun q hq ↦ ?_) ⟨hs, hC, h23⟩
  · match j, h with
    | 0, h => cases h; exact hC.g22 ▸ w1
    | 1, h => cases h; exact h23 ▸ w2
    | _ + 2, h => simp at h
  · have h4 : j < 2 := (List.getElem?_eq_some_iff.mp h).1
    have h4' : j2 < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hro : ∀ r, 6 ≤ r → r < 8 → r ∈ task.ro := by decide
    exact (hr.elim (fun h ↦ h (hro _ (by omega) (by omega))) fun h ↦ h (hro _ (by omega) (by omega))).elim
  · simp only [task, bodyCut, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [Env.base_eq (win_at (B := task) rfl _ k st'.data 0 rfl)]
      exact (BitVec.add_zero _).symm
    · rw [Env.base_eq (win_at (B := task) rfl _ k st'.data 1 rfl), h23]
      show BinOp.apply .add .W64 (gOf σ (A.envAt k g st.data) 22) (BitVec.ofNat 64 8) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hC.g22]
      exact (BitVec.add_zero _).symm

/-- **The captures** (19 to 22). -/
theorem run_caps (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur task (P_task c t cur) g st) :
    Eventually (c.x.tr rt cur) (fun st' ↦ ∃ g', c.x.At k cur caps (P_caps c t cur) g' st') st := by
  obtain ⟨hs, hC, h23⟩ := hA.at2.p
  obtain ⟨u1, -⟩ := word_rd he (w := (c.e.cap, c.e.outp.toNat)) (by simp [PlanEnv.words]) hC.ro
  obtain ⟨u2, -⟩ := word_rd he (w := (c.e.cap + 8#64, c.e.lp.toNat)) (by simp [PlanEnv.words]) hC.ro
  have l6 : (task.envAt k g st.data).load 6 0 8 = c.e.outp := load_wordAt' (by
    rw [Env.base_eq (win_at (B := task) rfl g k st.data 0 rfl), BitVec.add_zero, hC.g22]; exact u1)
  have l7 : (task.envAt k g st.data).load 7 0 8 = c.e.lp := load_wordAt' (by
    rw [Env.base_eq (win_at (B := task) rfl g k st.data 1 rfl), BitVec.add_zero, h23]; exact u2)
  refine hA.walk hp wTask ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨gOf σCaps (task.envAt k g st.data), ?_⟩, trivial⟩
  have hσ : ∀ j < 24, gOf σCaps (task.envAt k g st.data) j = g j := fun j hj ↦ gOf_lt (m := 24) (by decide) hj _
  have hC2 := hC.frame he hm.df (hm.kept_ro hA.at2.wf) (g' := gOf σCaps (task.envAt k g st.data)) (fun j hj ↦ hσ j (by omega)) (hσ _ (by decide)) rfl rfl
    fun q hq ↦ frame_same hA (mA := [(22, 8), (23, 8)]) rfl hC.bg hm (edgeOk2_within ok_task) (by decide) hq
  have e24 : gOf σCaps (task.envAt k g st.data) 24 = c.e.outp := l6
  have e25 : gOf σCaps (task.envAt k g st.data) 25 = c.e.lp := l7
  have e23 := (hσ 23 (by decide)).trans h23
  have hro : ∀ r, 6 ≤ r → r < 10 → r ∈ caps.ro ∧ r ∉ caps.born := by decide
  have w1 := win_word (cur := cur) (B := caps) (r := 6) he (w := (c.e.cap, c.e.outp.toNat)) (by simp [PlanEnv.words]) hC2.ro (by decide) (by decide)
  have w2 := win_word (cur := cur) (B := caps) (r := 7) he (w := (c.e.cap + 8#64, c.e.lp.toNat)) (by simp [PlanEnv.words]) hC2.ro (by decide) (by decide)
  have w3 := win_word (cur := cur) (B := caps) (r := 8) he (w := (c.e.outp, c.e.slots.toNat)) (by simp [PlanEnv.words]) hC2.ro (by decide) (by decide)
  have w4 := win_word (cur := cur) (B := caps) (r := 9) he (w := (c.e.lp, c.e.vec.toNat)) (by simp [PlanEnv.words]) hC2.ro (by decide) (by decide)
  refine stepN (B := caps) (mB := [(22, 8), (23, 8), (24, 8), (25, 8)]) he rfl (by decide) rfl hA hm hpc ok_task hC2.bg hC2.held.own (fun j gh n h ↦ ?_)
    (fun j j2 _ gh n gh2 n2 h h2 hr ↦ ?_) (fun q hq ↦ ?_) ⟨hs, hC2, e23, e24, e25⟩
  · match j, h with
    | 0, h => cases h; exact hC2.g22 ▸ w1
    | 1, h => cases h; exact e23 ▸ w2
    | 2, h => cases h; exact e24 ▸ w3
    | 3, h => cases h; exact e25 ▸ w4
    | _ + 4, h => simp at h
  · have h4 : j < 4 := (List.getElem?_eq_some_iff.mp h).1
    have h4' : j2 < 4 := (List.getElem?_eq_some_iff.mp h2).1
    exact (hr.elim (fun h ↦ h (hro _ (by omega) (by omega)).1) fun h ↦ h (hro _ (by omega) (by omega)).1).elim
  · simp only [caps, bodyCut, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [Env.base_eq (win_at (B := caps) rfl _ k st'.data 0 rfl)]
      exact (BitVec.add_zero _).symm
    · rw [Env.base_eq (win_at (B := caps) rfl _ k st'.data 1 rfl), e23]
      show BinOp.apply .add .W64 (gOf σCaps (task.envAt k g st.data) 22) (BitVec.ofNat 64 8) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hC2.g22]
      exact (BitVec.add_zero _).symm
    · rw [Env.base_eq (win_at (B := caps) rfl _ k st'.data 2 rfl)]
      exact (BitVec.add_zero _).symm
    · rw [Env.base_eq (win_at (B := caps) rfl _ k st'.data 3 rfl)]
      exact (BitVec.add_zero _).symm

/-- **The task's empty state** (22 to 31). -/
theorem run_lists (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur caps (P_caps c t cur) g st) :
    Eventually (c.x.tr rt cur) (fun st' ↦ ∃ g', c.x.At k cur lists (P_lists c t cur) g' st') st := by
  obtain ⟨hs, hC, -, h24, h25⟩ := hA.at2.p
  obtain ⟨u1, -⟩ := word_rd he (w := (c.e.outp, c.e.slots.toNat)) (by simp [PlanEnv.words]) hC.ro
  obtain ⟨u2, -⟩ := word_rd he (w := (c.e.lp, c.e.vec.toNat)) (by simp [PlanEnv.words]) hC.ro
  have l8 : (caps.envAt k g st.data).load 8 0 8 = c.e.slots := load_wordAt' (by
    rw [Env.base_eq (win_at (B := caps) rfl g k st.data 2 rfl), BitVec.add_zero, h24]; exact u1)
  have l9 : (caps.envAt k g st.data).load 9 0 8 = c.e.vec := load_wordAt' (by
    rw [Env.base_eq (win_at (B := caps) rfl g k st.data 3 rfl), BitVec.add_zero, h25]; exact u2)
  refine hA.walk hp wCaps ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨gOf σLists (caps.envAt k g st.data), ?_⟩, trivial⟩
  have hσ : ∀ j < 26, gOf σLists (caps.envAt k g st.data) j = g j := fun j hj ↦ gOf_lt (m := 26) (by decide) hj _
  have hC2 := hC.frame he hm.df (hm.kept_ro hA.at2.wf) (g' := gOf σLists (caps.envAt k g st.data)) (fun j hj ↦ hσ j (by omega)) (hσ _ (by decide)) rfl rfl
    fun q hq ↦ frame_same hA (mA := [(22, 8), (23, 8), (24, 8), (25, 8)]) rfl hC.bg hm (edgeOk2_within ok_caps) (by decide) hq
  have e28 : gOf σLists (caps.envAt k g st.data) 28 = c.e.vec := l9
  have e29 : gOf σLists (caps.envAt k g st.data) 29 = c.e.slots := l8
  have e26 : gOf σLists (caps.envAt k g st.data) 26 = c.e.vec + 8#64 := by
    show BinOp.apply .add .W64 ((caps.envAt k g st.data).load 9 0 8) (BitVec.ofNat 64 8) = _
    simp only [BinOp.apply, low_W64, ext_W64, l9]
  have e27 : gOf σLists (caps.envAt k g st.data) 27 = c.e.vec + 16#64 := by
    show BinOp.apply .add .W64 ((caps.envAt k g st.data).load 9 0 8) (BitVec.ofNat 64 16) = _
    simp only [BinOp.apply, low_W64, ext_W64, l9]
  have w1 := win_word (cur := cur) (B := lists) (r := 6) he (w := (c.e.vec + 8#64, c.e.lists.toNat)) (by simp [PlanEnv.words]) hC2.ro (by decide) (by decide)
  have w2 := win_word (cur := cur) (B := lists) (r := 7) he (w := (c.e.vec + 16#64, c.e.n)) (by simp [PlanEnv.words]) hC2.ro (by decide) (by decide)
  have hro : ∀ r, 6 ≤ r → r < 8 → r ∈ lists.ro := by decide
  refine stepN (B := lists) (mB := [(26, 8), (27, 8)]) he rfl (by decide) rfl hA hm hpc ok_caps hC2.bg hC2.held.own (fun j gh n h ↦ ?_)
    (fun j j2 _ gh n gh2 n2 h h2 hr ↦ ?_) (fun q hq ↦ ?_) ⟨hs, hC2, e28, e29, e26, e27⟩
  · match j, h with
    | 0, h => cases h; exact e26 ▸ w1
    | 1, h => cases h; exact e27 ▸ w2
    | _ + 2, h => simp at h
  · have h4 : j < 2 := (List.getElem?_eq_some_iff.mp h).1
    have h4' : j2 < 2 := (List.getElem?_eq_some_iff.mp h2).1
    exact (hr.elim (fun h ↦ h (hro _ (by omega) (by omega))) fun h ↦ h (hro _ (by omega) (by omega))).elim
  · simp only [lists, bodyCut, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [Env.base_eq (win_at (B := lists) rfl _ k st'.data 0 rfl), e26]
      show BinOp.apply .add .W64 (gOf σLists (caps.envAt k g st.data) 28) (BitVec.ofNat 64 8) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [e28]
      exact (BitVec.add_zero _).symm
    · rw [Env.base_eq (win_at (B := lists) rfl _ k st'.data 1 rfl), e27]
      show BinOp.apply .add .W64 (gOf σLists (caps.envAt k g st.data) 28) (BitVec.ofNat 64 16) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [e28]
      exact (BitVec.add_zero _).symm

/-- **The task's lists** (31 to 38): their end is not before their start. -/
theorem run_iter (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur lists (P_lists c t cur) g st) :
    Eventually (c.x.tr rt cur) (fun st' ↦ ∃ g', c.x.At k cur iter (P_iter c t cur) g' st') st := by
  obtain ⟨hs, hC, -, h29, h26, h27⟩ := hA.at2.p
  obtain ⟨n1, n2, n3, n4, -⟩ := task_num he hC.hi
  have e1024 : listsPerTask = 1024 := rfl
  have hhi : taskHi c t = min (1024 * t + 1024) c.e.n := rfl
  rw [e1024] at n1 n3
  obtain ⟨u1, -⟩ := word_rd he (w := (c.e.vec + 8#64, c.e.lists.toNat)) (by simp [PlanEnv.words]) hC.ro
  obtain ⟨u2, -⟩ := word_rd he (w := (c.e.vec + 16#64, c.e.n)) (by simp [PlanEnv.words]) hC.ro
  have l6 : (lists.envAt k g st.data).load 6 0 8 = c.e.lists := load_wordAt' (by
    rw [Env.base_eq (win_at (B := lists) rfl g k st.data 0 rfl), BitVec.add_zero, h26]; exact u1)
  have l7 : (lists.envAt k g st.data).load 7 0 8 = BitVec.ofNat 64 c.e.n := load_word (by
    rw [Env.base_eq (win_at (B := lists) rfl g k st.data 1 rfl), BitVec.add_zero, h27]; exact u2)
  have hlo : (Sym.bin .shl .W64 (.var 33) (.lit 10)).eval (lists.envAt k g st.data) = BitVec.ofNat 64 (1024 * t) := by
    rw [shl_eval (E := lists.envAt k g st.data) (a := .var 33) hC.g33 (by decide) (by omega)]
    congr 1
    omega
  have hend : (Sym.bin .add .W64 (.bin .shl .W64 (.var 33) (.lit 10)) (.lit 1024)).eval (lists.envAt k g st.data) = BitVec.ofNat 64 (1024 * t + 1024) := by
    show BinOp.apply .add .W64 ((Sym.bin .shl .W64 (.var 33) (.lit 10)).eval (lists.envAt k g st.data)) (BitVec.ofNat 64 1024) = _
    rw [hlo]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  have hhiE : hiS.eval (lists.envAt k g st.data) = BitVec.ofNat 64 (taskHi c t) := by
    show (if (SBool.not (.cmp .ult .W64 (.bin .add .W64 (.bin .shl .W64 (.var 33) (.lit 10)) (.lit 1024)) (.load 7 0 8))).eval (lists.envAt k g st.data) = true
      then (lists.envAt k g st.data).load 7 0 8 else (Sym.bin .add .W64 (.bin .shl .W64 (.var 33) (.lit 10)) (.lit 1024)).eval (lists.envAt k g st.data)) = _
    have hc : (SBool.not (.cmp .ult .W64 (.bin .add .W64 (.bin .shl .W64 (.var 33) (.lit 10)) (.lit 1024)) (.load 7 0 8))).eval (lists.envAt k g st.data) =
        decide (¬ 1024 * t + 1024 < c.e.n) := by
      rw [eval_not, ult_eval (b := .load 7 0 8) hend l7 (by omega) (by omega), decide_not]
    rw [hc, hend, l7, hhi]
    by_cases h : 1024 * t + 1024 < c.e.n
    · simp only [h, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.min_eq_left (by omega)]
    · simp only [h, not_false_eq_true, decide_true, ↓reduceIte]
      rw [Nat.min_eq_right (by omega)]
  have hlt : (SBool.cmp .ult .W64 hiS (.bin .shl .W64 (.var 33) (.lit 10))).eval (lists.envAt k g st.data) = false := by
    rw [ult_eval hhiE hlo (by omega) (by omega)]
    exact decide_eq_false (by omega)
  refine hA.walk hp wLists ⟨rfl, trivial, trivial⟩ ⟨fun st' ⟨_, hc, _⟩ ↦ absurd (hlt.symm.trans hc.1) (by decide), fun st' ⟨hm, _, hpc⟩ ↦
    .done _ ⟨gOf σIter (lists.envAt k g st.data), ?_⟩, trivial⟩
  have hσ : ∀ j < 30, gOf σIter (lists.envAt k g st.data) j = g j := fun j hj ↦ gOf_lt (m := 30) (by decide) hj _
  have hC2 := hC.frame he hm.df (hm.kept_ro hA.at2.wf) (g' := gOf σIter (lists.envAt k g st.data)) (fun j hj ↦ hσ j (by omega)) (hσ _ (by decide)) rfl rfl
    fun q hq ↦ frame_same hA (mA := [(26, 8), (27, 8)]) rfl hC.bg hm (edgeOk2_within ok_lists) (by decide) hq
  exact step0 (B := iter) he rfl (by decide) rfl rfl hA hm hpc ok_lists hC2.bg hC2.held.own ⟨hs, hC2, (hσ _ (by decide)).trans h29, hhiE, l6⟩

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
