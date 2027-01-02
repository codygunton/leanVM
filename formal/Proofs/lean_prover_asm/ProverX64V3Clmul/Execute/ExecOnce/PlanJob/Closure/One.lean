module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.End

/-!
# `Plan::new::{closure#0}` (x86-64): phase one, a task's first hint

- `state_new`: the numbering's empty state, and the iterator over the task's lists. `go_iter` (38): the first call of `next`.
- `cnt_eval`: a hints' iterator's count. `iter_loads`: the iterator's words.
- `go_next1` (55): to the task's end, or the ids' first capacity. `go_hint1` (126): `malloc`. `run_mal` (134), `run_first` (136): the first id.
- `P2`: the facts of phase two, the iterator at 200, the ids in their block.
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

/-- **Phase two**: the numbering's state, the iterator at 200, `r` hints left; the ids in a block at ghost 43 of ghost 44's capacity, their number
in ghost 45; `ex` the cut's own facts. -/
def P2 (ex : (Nat → BitVec 64) → IterPos → List (String × Nat) → List Nat → Bool → Prop) (r : Nat) (cur : List Region) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ hs h names pr p ids, Cm c cur g d t hs (h.blocks ++ idsBlk (g 43) (g 44).toNat) ∧ g 29 = c.e.slots ∧ NumS c d.dmem 200 h names pr p ∧
    (p.rem c.ls).length = r ∧ IdsAt d.dmem (g 43) (g 44).toNat ids ∧ g 45 = BitVec.ofNat 64 ids.length ∧ ex g p names ids pr

/-- After the first `next`, of `H` hints. -/
def P_next1 (H : Nat) (cur : List Region) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ r, P1 c t (fun _ ↦ []) (fun g p names pr ↦ Res c g t p names [] pr) r cur g d ∧ H = r + (if (g 34).setWidth 32 = 0#32 then 0 else 1)

/-- One more number, in the ghost `j`. -/
def More (g : Nat → BitVec 64) (j : Nat) (p : IterPos) (names : List (String × Nat)) (ids : List Nat) (pr : Bool) : Prop :=
  ∃ v, (g j).setWidth 32 = BitVec.ofNat 32 v ∧ Prog c t p names (ids ++ [v]) pr

/-- Before the ids' `malloc`. -/
def P_hint1 (r : Nat) : List Region → (Nat → BitVec 64) → MachineData → Prop :=
  P1 c t (fun _ ↦ []) (fun g p names pr ↦ More c t g 35 p names [] pr ∧ (g 52).toNat + (g 53).toNat ≤ (p.rem c.ls).length) r

/-- The ids' first capacity. -/
abbrev cap1 (g : Nat → BitVec 64) : Nat := (g 40).toNat + 1

/-- After it. -/
def P_mal (r : Nat) : List Region → (Nat → BitVec 64) → MachineData → Prop :=
  P1 c t (fun g ↦ if g 39 = 0#64 then [] else idsBlk (g 39) (cap1 g)) (fun g p names pr ↦ More c t g 35 p names [] pr ∧ cap1 g < 2 ^ 34 ∧ (g 39 = 0#64 → Host.refuses)) r

/-- At the first id. -/
def P_first (r : Nat) : List Region → (Nat → BitVec 64) → MachineData → Prop :=
  P1 c t (fun g ↦ idsBlk (g 39) (cap1 g)) (fun g p names pr ↦ More c t g 35 p names [] pr ∧ cap1 g < 2 ^ 34) r

/-- At the loop's head. -/
def P_loop (r : Nat) : List Region → (Nat → BitVec 64) → MachineData → Prop := P2 c t (fun _ p names ids pr ↦ Prog c t p names ids pr) r

end

end

public section

section
variable [Host] {c : CC} {t : Nat}

omit [Host] in
/-- A shift by 3, and the product with `5⁻¹`: a number of hints. -/
theorem inv5 (r : Nat) (hr : 40 * r < 2 ^ 64) : BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 (40 * r)) (BitVec.ofNat 64 3))
    (BitVec.ofNat 64 14757395258967641293) = BitVec.ofNat 64 r := by
  have h1 : BinOp.apply .shr .W64 (BitVec.ofNat 64 (40 * r)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (5 * r) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount Width.W64 (BitVec.ofNat 64 3) = 3 from by decide]
    show (BitVec.ofNat 64 (40 * r)) >>> 3 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_of_ofNat rfl hr, toNat_of_ofNat rfl (by omega)]
    omega
  rw [h1]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_mul]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- **The iterator's words**, loaded from the frame. -/
theorem iter_loads {E : Env} {o : Nat} {h : NumHeap} {names : List (String × Nat)} {pr : Bool} {p : IterPos} (hN : NumS c E.mem0 o h names pr p)
    (hb : E.base 0 = c.base) : (Sym.load 0 (o + 56) 8).eval E = 0#64 ∧
      match p.front with
      | none => (Sym.load 0 (o + 40) 8).eval E = 0#64
      | some j => (Sym.load 0 (o + 40) 8).eval E = c.hp (p.i - 1) + BitVec.ofNat 64 (40 * j) ∧
          (Sym.load 0 (o + 48) 8).eval E = c.hp (p.i - 1) + BitVec.ofNat 64 (40 * (c.ls.getD (p.i - 1) ([], 0)).1.length) := by
  obtain ⟨-, -, -, -, -, -, -, -, hf, w56⟩ := hN.iter
  have l : ∀ {a : Nat} {x : BitVec 64}, WordAt E.mem0 (c.base + BitVec.ofNat 64 o + BitVec.ofNat 64 a) 8 x.toNat →
      (Sym.load 0 (o + a) 8).eval E = x := fun {a x} hw ↦ load_wordAt' (by rw [hb, ← addr_add c.base o a]; exact hw)
  refine ⟨l (a := 56) (x := 0#64) w56, ?_⟩
  obtain ⟨i, hi, front⟩ := p
  cases front with
  | none => exact l (a := 40) (x := 0#64) hf
  | some j => exact ⟨l (a := 40) hf.2.2.1, l (a := 48) hf.2.2.2⟩

/-- **The front's hints** are among those left. -/
theorem front_num (he : c.Entry) {i hi j : Nat} (h1 : 1 ≤ i) (h2 : i ≤ hi) (h3 : hi ≤ c.ls.length) (hj : j ≤ (c.ls.getD (i - 1) ([], 0)).1.length) :
      (c.hp (i - 1) + BitVec.ofNat 64 (40 * (c.ls.getD (i - 1) ([], 0)).1.length)) - (c.hp (i - 1) + BitVec.ofNat 64 (40 * j)) =
        BitVec.ofNat 64 (40 * ((c.ls.getD (i - 1) ([], 0)).1.length - j)) ∧
      40 * (c.ls.getD (i - 1) ([], 0)).1.length < 2 ^ 64 ∧
      (c.ls.getD (i - 1) ([], 0)).1.length - j ≤ ((IterPos.mk i hi (some j)).rem c.ls).length := by
  have hlt : i - 1 < c.ls.length := by omega
  obtain ⟨-, -, -, hnw, -⟩ := he.lists.2.2.2 (i - 1) hlt
  have hg : c.ls.getD (i - 1) ([], 0) = c.ls[i - 1] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
  rw [hg] at hj ⊢
  unfold NoWrap at hnw
  refine ⟨?_, by omega, ?_⟩
  · rw [show 40 * c.ls[i - 1].1.length = 40 * j + 40 * (c.ls[i - 1].1.length - j) by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
      BitVec.add_comm _ (BitVec.ofNat 64 (40 * (c.ls[i - 1].1.length - j))), BitVec.add_sub_cancel]
  · simp only [IterPos.rem, hg, List.length_append, List.length_drop]
    omega

end

section
variable [Host] {c : CC} {k : Nat} {rt : Runtime} {tb : BitVec 64} {stop : MachineState → Prop} {cur : List Region} {g : Nat → BitVec 64}
  {st st' : MachineState} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {t : Nat}

omit [Host] in
/-- What `next` writes is in the ranges of its two calls. -/
theorem clim_ok : (∀ q ∈ [(15, 1), (48, 24), (168, 32), (96, 72)], ∃ l ∈ clim1.tail, l.1 = 0 ∧ l.2.1 ≤ q.1 ∧ q.1 + q.2 ≤ l.2.2) ∧
    ∀ q ∈ [(15, 1), (48, 24), (168, 32), (200, 72)], ∃ l ∈ clim2.tail, l.1 = 0 ∧ l.2.1 ≤ q.1 ∧ q.1 + q.2 ≤ l.2.2 := by decide

/-- The frame is data memory. -/
theorem frame_mapped (he : c.Entry) (hA : c.x.At k cur A P g st) (hk : Kept st.data.dmem st'.data.dmem) {a n : Nat} (h : a + n ≤ 328) :
    Mapped st'.data.dmem (c.base + BitVec.ofNat 64 a) n := fun i hi ↦ by
  rw [addr_add]
  obtain ⟨-, h2, h3⟩ := clean_frame (x := c.x) he.fn
  have hi' : a + i < c.x.F + 8 := by show a + i < 320 + 8; omega
  exact hk _ (hA.mapped (h3 _ hi').1 (h2 _ hi'))

/-- **The first call of `next`** (38 to 55). -/
theorem go_iter (he : c.Entry) (hp : Placed code k) (hNx : NextFn rt c.S tb stop) (hA : c.x.At k cur iter (P_iter c t cur) g st) {n : Nat}
    (ih : ∀ cur' g' st2, c.x.At k cur' next1 (P_next1 c t (taskHints c.ls t).length cur') g' st2 → GO rt tb stop c n cur' st2) :
    GO rt tb stop c (n + 3) cur st := by
  obtain ⟨hs, hC, h29, h30, h31⟩ := hA.at2.p
  obtain ⟨n1, n2, n3, n4, n5⟩ := task_num he hC.hi
  have e1024 : listsPerTask = 1024 := rfl
  rw [e1024] at n1 n3
  refine .runs (hA.walk hp wIter ⟨rfl, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ (.inr ?_), trivial⟩)
  have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.at2.wf
  have hw := callOk2_within ok_iter
  have hb0 := base_at (B := iter) (more := []) rfl hC.bg k st.data (r := 0) (by decide) rfl
  have b0 := Env.base_eq hb0
  have hC1 : Cm c cur g st'.data t hs [] := hC.frame he hm.df hk1 (fun _ _ ↦ rfl) rfl rfl rfl fun q hq ↦
    frame_same hA (mA := []) rfl hC.bg hm hw (by decide) hq
  have pt : ∀ o : Nat, (Sym.ptr 0 o).eval (iter.envAt k g st.data) = c.base + BitVec.ofNat 64 o := fun o ↦ by
    show (iter.envAt k g st.data).base 0 + BitVec.ofInt 64 o = _
    rw [b0, BitVec.ofInt_natCast]
  -- the state's words, known at the cut
  have kw : ∀ {o v : Nat}, (⟨0, o, 8, .lit v⟩ : Write) ∈ initWords → o + 8 ≤ 96 ∨ 168 ≤ o ∧ o + 8 ≤ 328 → 8 ≤ o → v < 2 ^ 64 →
      WordAt st'.data.dmem (c.base + BitVec.ofNat 64 o) 8 v := fun {o v} hmem ho h8 hv ↦ by
    have := word_of hA (w := ⟨0, o, 8, .lit v⟩) (List.mem_append_right _ hmem) rfl
    rw [b0] at this
    replace this : WordAt st.data.dmem (c.base + BitVec.ofNat 64 o) 8 (BitVec.ofNat 64 v).toNat := this
    rw [toNat_of_ofNat rfl hv] at this
    exact word_agree this fun q hq ↦ frame_obj he hA (mA := []) rfl hC.bg hm hw (a := o) (n := 8) (by omega) (fun l hl ↦ by
      simp only [limI, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> exact .inl ⟨rfl, by simp only; omega⟩) hq
  have w48 := kw (o := 48) (v := 0) (by simp [initWords]) (by omega) (by omega) (by decide)
  have w56 := kw (o := 56) (v := 8) (by simp [initWords]) (by omega) (by omega) (by decide)
  have w64 := kw (o := 64) (v := 0) (by simp [initWords]) (by omega) (by omega) (by decide)
  have w176 := kw (o := 176) (v := 0) (by simp [initWords]) (by omega) (by omega) (by decide)
  have w184 := kw (o := 184) (v := 0) (by simp [initWords]) (by omega) (by omega) (by decide)
  have w192 := kw (o := 192) (v := 0) (by simp [initWords]) (by omega) (by omega) (by decide)
  have hob : ∀ {o n v : Nat}, o + n ≤ 96 ∨ 168 ≤ o ∧ o + n ≤ 328 → 8 ≤ o → WordAt st.data.dmem (c.base + BitVec.ofNat 64 o) n v →
      WordAt st'.data.dmem (c.base + BitVec.ofNat 64 o) n v := fun {o n v} ho h8 hw' ↦
    word_agree hw' fun q hq ↦ frame_obj he hA (mA := []) rfl hC.bg hm hw (a := o) (n := n) (by omega) (fun l hl ↦ by
      simp only [limI, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> exact .inl ⟨rfl, by simp only; omega⟩) hq
  have w168 : WordAt st'.data.dmem (c.base + BitVec.ofNat 64 168) 8 grpAddr.toNat := hob (by omega) (by omega) (by
    have := word_of hA (w := ⟨0, 168, 8, .label emptyGroupLabel⟩) (List.mem_append_right _ (by simp [initWords])) rfl
    rw [b0] at this
    exact this)
  have w15 : WordAt st'.data.dmem (c.base + BitVec.ofNat 64 15) 1 0 := hob (by omega) (by omega) (ProverAsm.Runtime.wordAt_of_digits (by decide)
    fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      have := hA.at2.m.known ⟨0, 15, 1, .lit 0⟩ (List.mem_append_right _ (by simp [initWords])) 0 (by decide)
      rw [BitVec.add_zero]
      rw [b0] at this
      exact this)
  -- the iterator's words
  have v0 := words_at hm hb0 mem_iter.1 (i := 0) (by decide) (by decide) (pt 168)
  have v1 := words_at hm hb0 mem_iter.1 (i := 1) (by decide) (by decide) (pt 48)
  have v2 := words_at hm hb0 mem_iter.1 (i := 2) (by decide) (by decide) (pt 15)
  have hlo : (Sym.bin .shl .W64 (.bin .shl .W64 (.var 33) (.lit 10)) (.lit 5)).eval (iter.envAt k g st.data) = BitVec.ofNat 64 (32 * (1024 * t)) := by
    have h1 := shl_eval (E := iter.envAt k g st.data) (a := .var 33) (s := 10) hC.g33 (by decide) (by omega)
    rw [shl_eval (E := iter.envAt k g st.data) h1 (by decide) (by omega)]
    congr 1
    omega
  have hhi : (Sym.bin .shl .W64 (.var 30) (.lit 5)).eval (iter.envAt k g st.data) = BitVec.ofNat 64 (32 * taskHi c t) := by
    rw [shl_eval (E := iter.envAt k g st.data) (a := .var 30) h30 (by decide) (by omega)]
    congr 1
    omega
  have v3 := words_at hm hb0 mem_iter.1 (i := 3) (by decide) (by decide) (x := listAddr c.e (1024 * t)) (by
    show BinOp.apply .add .W64 (g 31) ((Sym.bin .shl .W64 (.bin .shl .W64 (.var 33) (.lit 10)) (.lit 5)).eval (iter.envAt k g st.data)) = _
    rw [hlo, h31]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl)
  have v4 := words_at hm hb0 mem_iter.1 (i := 4) (by decide) (by decide) (x := listAddr c.e (taskHi c t)) (by
    show BinOp.apply .add .W64 (g 31) ((Sym.bin .shl .W64 (.var 30) (.lit 5)).eval (iter.envAt k g st.data)) = _
    rw [hhi, h31]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl)
  have v5 := words_at hm hb0 mem_iter.1 (i := 5) (by decide) (by decide) (x := 0#64) rfl
  have v7 := words_at hm hb0 mem_iter.2 (i := 0) (by decide) (by decide) (x := 0#64) rfl
  have ad : ∀ a b : Nat, c.base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = c.base + BitVec.ofNat 64 (a + b) := fun a b ↦ addr_add c.base a b
  have hbytes := he.consts.2.2.1
  have hN : NumS c st'.data.dmem 96 ⟨⟨0, 8⟩, grpAddr, noTbl⟩ [] false ⟨1024 * t, taskHi c t, none⟩ := by
    refine ⟨⟨⟨w48, by rw [← ad 48 8] at w56; exact w56, by rw [← ad 48 16] at w64; exact w64, Nat.zero_le _⟩, Nat.zero_le _, fun i hi ↦ absurd hi (Nat.not_lt_zero _),
      ⟨w168, by rw [← ad 168 8] at w176; exact w176, by rw [← ad 168 16] at w184; exact w184, by rw [← ad 168 24] at w192; exact w192,
        he.consts.2.2.2.1, fun j hj ↦ ?_, fun i _ hf ↦ absurd (show HashTable.ctrlEmpty.toNat < 0x80 from hf) (by decide)⟩, noTbl_rep, w15, rfl⟩,
      fun _ ↦ rfl, ⟨frame_mapped he hA hk1 (by omega), v0, by rw [← ad 96 8] at v1; exact v1, by rw [← ad 96 16] at v2; exact v2,
        by rw [← ad 96 24] at v3; exact v3, by rw [← ad 96 32] at v4; exact v4, n3, n5 ▸ n4, by rw [← ad 96 40] at v5; exact v5,
        by rw [← ad 96 56] at v7; exact v7⟩⟩
    have hj' : j < 16 := by
      unfold HashTable.ctrlLen at hj
      exact hj
    have hq := (he.constsR (grpAddr, 16) (by simp [planConstRegions])).2 _ (inRange_base_add (b := grpAddr) hj')
    show st'.data.dmem.get? (grpAddr + BitVec.ofNat 64 j) = _
    rw [hC1.ro _ (.inl hq), hbytes j (by simpa using hj'), List.getElem_replicate]
    rfl
  have hrem : (IterPos.mk (1024 * t) (taskHi c t) none).rem c.ls = taskHints c.ls t := by
    have := rem_task c.ls (t := t)
    rw [← n5] at this
    exact this
  obtain ⟨r1, r2⟩ := call_iter
  have hsp : rspOf st'.data = c.base := ((hm.regs .rsp _ r1).trans (pt 0)).trans (BitVec.add_zero _)
  have hdi : reg st'.data .rdi = c.base + BitVec.ofNat 64 96 := (hm.regs .rdi _ r2).trans (pt 96)
  have hbk : (NumHeap.mk ⟨0, 8⟩ grpAddr noTbl).blocks = [] := by simp [NumHeap.blocks, VecHdr.block, HashTable.block, noTbl]
  refine go_next (B := next1) (P' := fun cur' ↦ P_next1 c t (taskHints c.ls t).length cur') (extra := []) (ids := []) he hNx hA rfl hm hpc.1 hpc.2
    ok_iter hC.bg (by rw [hbk]; exact hC1) hN ⟨[], hrem, rfl⟩ (.inl rfl) hsp hdi (fun a n h ↦ clim_ok.1 (a, n) h) rfl (by decide) rfl rfl
    (fun cur' g' st2 h' names' pr' p' hgj hC' hN' hR hl _ ↦ ⟨_, ⟨hs, h', names', pr', p', hC', (hgj 29 (by decide) (by decide)).trans h29, hN', rfl, hR⟩, ?_⟩) ih
  rw [← hl, hrem]

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
