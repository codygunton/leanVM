module

public import ProverAsm.Layout.X64.Build.Sources.Checks
public import ProverAsm.Layout.X64.Build.Sources.Lists
public import ProverAsm.Layout.X64.Build.Sources.Model
public import ProverAsm.Bus.X64.LayoutTables.DropFlushes.Spec

/-!
# `block_kappa_sources` inlined into `cpu::prove_execution`: the tables in memory

`TabOk` is what `verifier::layout::tables` leaves: its six tables in `dT`, in blocks that are all different. `restR` are
the blocks that are left before table `t`. `Sta.word` and `Sta.more` read a table's words at a cut: the run keeps the
bytes of the blocks that are left.
-/

namespace ProverAsm.Layout.X64.Sources

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.HeapRun
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Layout.Verifier

@[expose] public section

/-- **The tables in `dT`**, with the shape `s`. -/
structure TabOk (E : Ctx) (s : TablesShape) : Prop where
  len : s.tables.length = 6
  room : 6 ≤ E.cap.toNat
  at_ : ∀ t (h : t < s.tables.length), TableAt E.dT.dmem (off E.tb (104 * t)) (tab t) s.tables[t]
  nodup : (E.blk :: s.tables.flatMap TableShape.blocks).Nodup
  map : ∀ b ∈ E.blk :: s.tables.flatMap TableShape.blocks, Mapped E.dT.dmem b.1 b.2

/-- The blocks that are left before table `t`: the tables' buffer and those of the tables from `t` on. -/
def restR (E : Ctx) (s : TablesShape) (t : Nat) : List Blk :=
  E.blk :: (s.tables.drop t).flatMap TableShape.blocks

/-- The blocks that are left of the table `u`, before its name `i`, with the blocks `Q` of the later tables. -/
def nameR (E : Ctx) (u : TableShape) (i : Nat) (Q : List Blk) : List Blk :=
  E.blk :: (u.columns.block 24 ++ (u.names.drop i).flatMap (·.block 1) ++ u.padding.block 24 ++ u.flushes.blocks ++ Q)

/-- The values of a table's ghosts. -/
def elV (u : TableShape) : List (Nat × BitVec 64) :=
  [(40, BitVec.ofNat 64 u.columns.cap), (41, u.columns.ptr), (42, BitVec.ofNat 64 u.padding.cap), (43, u.padding.ptr),
    (44, BitVec.ofNat 64 u.flushes.push.buf.cap), (45, u.flushes.push.buf.ptr),
    (46, BitVec.ofNat 64 u.flushes.pull.buf.cap), (47, u.flushes.pull.buf.ptr)]

/-- `g` with the values `J`. -/
def setG (g : Nat → BitVec 64) (J : List (Nat × BitVec 64)) (j : Nat) : BitVec 64 := (J.lookup j).getD (g j)

end

public section

theorem elV_keys (u : TableShape) : (elV u).map (·.1) = gsT := rfl

theorem setG_out {g : Nat → BitVec 64} {J : List (Nat × BitVec 64)} {j : Nat} (h : j ∉ J.map (·.1)) :
    setG g J j = g j := by
  unfold setG
  rw [List.lookup_eq_none_iff.mpr fun p hp => by
    simp only [bne_iff_ne, ne_eq]
    exact fun he => h (he ▸ List.mem_map_of_mem hp)]
  rfl

theorem setG_in {g : Nat → BitVec 64} : ∀ {J : List (Nat × BitVec 64)}, (J.map (·.1)).Nodup →
    ∀ p ∈ J, setG g J p.1 = p.2
  | [], _, p, hp => absurd hp List.not_mem_nil
  | (j, x) :: J, hn, p, hp => by
    rw [List.map_cons, List.nodup_cons] at hn
    unfold setG
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · have hne : p.1 ≠ j := fun he => hn.1 (he ▸ List.mem_map_of_mem hp)
      rw [List.lookup_cons, beq_false_of_ne hne]
      exact setG_in hn.2 p hp

theorem restR_eq (E : Ctx) (s : TablesShape) {t : Nat} (h : t < s.tables.length) :
    restR E s t = nameR E s.tables[t] 0 ((s.tables.drop (t + 1)).flatMap TableShape.blocks) := by
  unfold restR nameR TableShape.blocks
  rw [List.drop_eq_getElem_cons h, List.drop_zero, List.flatMap_cons]

theorem restR_nodup {E : Ctx} {s : TablesShape} (h : TabOk E s) (t : Nat) : (restR E s t).Nodup := by
  have := h.nodup
  rw [List.nodup_cons] at this ⊢
  exact ⟨fun hc => this.1 (((List.drop_sublist t s.tables).flatMap _).subset hc),
    ((List.drop_sublist t s.tables).flatMap _).nodup this.2⟩

theorem restR_sub {E : Ctx} {s : TablesShape} (t : Nat) :
    ∀ b ∈ restR E s t, b ∈ E.blk :: s.tables.flatMap TableShape.blocks := fun b hb => by
  rcases List.mem_cons.mp hb with rfl | hb
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (((List.drop_sublist t s.tables).flatMap _).subset hb)

section
variable [Host] {E : Ctx} {A B : Cut2} {L : Lists} {R : List Blk} {V : List (Nat × BitVec 64)}
  {g : Nat → BitVec 64} {σ : RtState} {st : MachineState} {rsA : List (Nat × Nat)}

/-- **The blocks that are left are as in `dT`.** -/
theorem Sta.agree (h : Sta E A L R V g σ st) (hm : ∀ b ∈ R, Mapped E.dT.dmem b.1 b.2) :
    Agree E.dT.dmem st.data.dmem R := fun p ⟨b, hb, hp⟩ => by
  obtain ⟨i, hi, rfl⟩ := exists_off hp
  have h1 := (h.run.heap.txt _ (List.mem_append_right _ (List.mem_map.mpr ⟨b, hb, rfl⟩))).2 i
    (by simpa [NativeRustcX64.bytesOf] using hi)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm b hb i hi)
  rw [h1]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [hy, Option.getD_some]

/-- **More of a state at a cut of the loop**, with new values `J` of ghosts that the cut does not name. -/
theorem Sta.more (h : Sta E A L R V g σ st) (hA : site.IsCut A rsA) (hB : site.IsCut B rsA) {J : List (Nat × BitVec 64)}
    (hJ : (J.map (·.1)).Nodup) (hck : (freeOk A (J.map (·.1)) && B.i == A.i && B.ro == A.ro && B.ret == A.ret &&
      B.vregs.isEmpty && regsOnce A && (gs0.all fun j => !(J.map (·.1)).contains j)) = true)
    (hr : ∀ p ∈ B.regs, p ∈ A.regs ∨ reg st.data p.1 = p.2.eval (A.envAt E.k (setG g J) st.data))
    (hw : ∀ w ∈ B.words, w ∈ A.words ∨ ∀ i < w.n, st.data.dmem.get? ((A.envAt E.k (setG g J) st.data).base w.r +
      BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval (A.envAt E.k (setG g J) st.data)) i))
    {V' : List (Nat × BitVec 64)} (hV : ∀ p ∈ V', p ∈ J ∨ p ∈ V ∧ p.1 ∉ J.map (·.1)) :
    Sta E B L R V' (setG g J) σ st := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at hck
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hck
  refine ⟨h.start, (h.at_.ghosts hA h1 fun j hj => setG_out hj).more hA hB h2 h3 h4 h5 h6 hr hw site_ok, h.run, h.dif,
    fun p hp => ?_, h.tbl⟩
  rcases List.mem_append.mp hp with hp | hp
  · have hk : p.1 ∈ gs0 := by
      rcases List.mem_append.mp hp with hp | hp
      · simp only [lv, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · simp only [Ctx.vals, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [setG_out (h7 _ hk)]
    exact h.vals p (List.mem_append_left _ hp)
  · rcases hV p hp with hp | ⟨hp, hn⟩
    · exact setG_in hJ p hp
    · rw [setG_out hn]
      exact h.vals p (List.mem_append_right _ hp)

/-- A word of memory, from `dT`. -/
theorem word_dT {d dT : DataMem} {R : List Blk} (hag : Agree dT d R) {a : BitVec 64} {v : Nat} (hu : UsizeAt dT a v)
    (hin : ∀ i < 8, InRegions R (a + BitVec.ofNat 64 i)) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 v) i) := fun i hi => by
  rw [hag _ (hin i hi)]
  exact bytes_of_usizeAt hu i hi

end

/-! ## A table's words -/

section
variable [Host] {E : Ctx} {A B : Cut2} {L : Lists} {R : List Blk} {V : List (Nat × BitVec 64)}
  {g : Nat → BitVec 64} {σ : RtState} {st : MachineState} {rsA : List (Nat × Nat)} {s : TablesShape}

/-- The numbers of table `t`. -/
theorem nums {t : Nat} (h : t < 6) : (tab t).opcode = t ∧ (tab t).columns.length = nCol t ∧
    (tab t).padding.length = nCol t ∧ (tab t).flushes.push.length = nPush t ∧
    (tab t).flushes.pull.length = nPush t ∧ DropFlushes.RowsOk (tab t).flushes := by
  have := tab_nums t h
  simp only [tabNums, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at this
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := this
  have hp : 0 < nPush t := by
    have : ∀ t < 6, 0 < nPush t := by decide
    exact this t h
  refine ⟨h1, h2, h3, h4, h5, fun he => ?_, fun he => ?_, fun r hr => ?_⟩
  · rw [he] at h4
    exact absurd h4.symm (Nat.ne_of_gt hp)
  · rw [he] at h5
    exact absurd h5.symm (Nat.ne_of_gt hp)
  · exact (List.mem_append.mp hr).elim (h6 r) (h7 r)

/-- **The loop's head with table `t`'s words.** -/
theorem head_more (hT : TabOk E s) {t : Nat} (ht : t < 6) (h : Sta E (cH t) L (restR E s t) V g σ st) :
    ∃ (h' : t < s.tables.length) (g' : Nat → BitVec 64),
      Sta E (cHead t) L (restR E s t) (elV s.tables[t]) g' σ st := by
  have ht' : t < s.tables.length := by rw [hT.len]; exact ht
  refine ⟨ht', setG g (elV s.tables[t]), ?_⟩
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums ht
  have hta := hT.at_ t ht'
  have hag := h.agree fun b hb => hT.map b (restR_sub t b hb)
  have hbase : (cH t).rs[5]? = some (37, 624) := rfl
  have h37 : g 37 = E.tb := h.val (List.mem_append_left _ (List.mem_append_right _ (by simp [Ctx.vals])))
  have hb5 : ((cH t).envAt E.k (setG g (elV s.tables[t])) st.data).base 5 = E.tb := by
    show setG g _ 37 = _
    rw [setG_out (by rw [elV_keys]; decide), h37]
  have hroom := hT.room
  have hck : ∀ t < 6, (freeOk (cH t) gsT && (cHead t).i == (cH t).i && (cHead t).ro == (cH t).ro &&
      (cHead t).ret == (cH t).ret && (cHead t).vregs.isEmpty && regsOnce (cH t) &&
      (gs0.all fun j => !gsT.contains j)) = true := by decide +kernel
  refine h.more (lcut_is ..) (lcut_is ..) (J := elV s.tables[t]) (by rw [elV_keys]; decide) (by
    rw [elV_keys]; exact hck t ht) (fun p hp => .inl hp) (fun w hw => ?_) fun p hp => .inl hp
  have hw' : w ∈ elemW 5 (104 * t) t ++ (l0 t).words ++ site.wordS := hw
  rw [List.append_assoc] at hw'
  rcases List.mem_append.mp hw' with hw | hw
  swap
  · exact .inl hw
  refine .inr ?_
  -- the bytes of the record are in the tables' buffer
  have hin : ∀ o, o + 8 ≤ 104 → ∀ i < 8, InRegions (restR E s t) (off (off E.tb (104 * t)) o + BitVec.ofNat 64 i) :=
    fun o ho i hi => ⟨E.blk, List.mem_cons_self, by
      rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact inRange_lt (by simp only [Ctx.blk]; omega)⟩
  have key : ∀ {o v : Nat} {x : Sym}, o + 8 ≤ 104 → UsizeAt E.dT.dmem (off (off E.tb (104 * t)) o) v →
      x.eval ((cH t).envAt E.k (setG g (elV s.tables[t])) st.data) = BitVec.ofNat 64 v →
      ∀ i < (⟨5, 104 * t + o, 8, x⟩ : Write).n, st.data.dmem.get?
        (((cH t).envAt E.k (setG g (elV s.tables[t])) st.data).base 5 + BitVec.ofNat 64 (104 * t + o + i)) =
        some (byteOf (x.eval ((cH t).envAt E.k (setG g (elV s.tables[t])) st.data)) i) := fun {o v x} ho hu hx i hi => by
    have := word_dT hag hu (hin o ho) i hi
    rw [hb5, hx, ← this, off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      Nat.add_assoc]
  have ev : ∀ {j : Nat} {x : BitVec 64}, (j, x) ∈ elV s.tables[t] →
      (Sym.var j).eval ((cH t).envAt E.k (setG g (elV s.tables[t])) st.data) = x := fun hj =>
    setG_in (by rw [elV_keys]; decide) _ hj
  have evp : ∀ {j : Nat} {x : BitVec 64}, (j, x) ∈ elV s.tables[t] →
      (Sym.var j).eval ((cH t).envAt E.k (setG g (elV s.tables[t])) st.data) = BitVec.ofNat 64 x.toNat := fun hj => by
    rw [ev hj, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hz : ∀ a : BitVec 64, off a 0 = a := fun a => BitVec.add_zero a
  have hoo : ∀ {a : BitVec 64} {x y v : Nat}, UsizeAt E.dT.dmem (off (off a x) y) v →
      UsizeAt E.dT.dmem (off a (x + y)) v := fun {a x y v} hu => by
    rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at hu
  obtain ⟨⟨⟨c0, c1, c2, -⟩, -⟩, ⟨p0, p1, p2, -⟩, -, ⟨⟨⟨u0, u1, u2, -⟩, -⟩, ⟨⟨l0', l1', l2', -⟩, -⟩⟩, hop⟩ := hta
  rw [n2] at c2
  rw [n3] at p2
  rw [n4] at u2
  rw [n5] at l2'
  rw [n1] at hop
  simp only [elemW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key (o := 0) (by decide) (by rw [hz]; exact c0) (ev (by simp [elV]))
  · exact key (by decide) c1 (evp (by simp [elV]))
  · exact key (by decide) c2 rfl
  · exact key (by decide) p0 (ev (by simp [elV]))
  · exact key (by decide) (hoo p1) (evp (by simp [elV]))
  · exact key (by decide) (hoo p2) rfl
  · exact key (by decide) u0 (ev (by simp [elV]))
  · exact key (by decide) (hoo u1) (evp (by simp [elV]))
  · exact key (by decide) (hoo u2) rfl
  · exact key (by decide) (hoo l0') (ev (by simp [elV]))
  · exact key (by decide) (hoo (hoo l1')) (evp (by simp [elV]))
  · exact key (by decide) (hoo (hoo l2')) rfl
  · exact key (by decide) hop rfl

end

end

end ProverAsm.Layout.X64.Sources
