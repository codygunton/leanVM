module

public import ProverX64V3Clmul.KeccakGkr.Frame
public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.Cfg.RtPost

/-!
# What the proof of `POOL`'s setup shares (x86-64)

Pointwise facts about byte ranges, words read and written by a walk, and a run's effect on the runtime:

- `exists_of_inRange`, `inRange_ofNat`, `apart_of_inRange`: a range's bytes, and two ranges without a common byte;
- `wfro_split`: a walk's environment, its writable regions first;
- `known_word`, `wordAt_leaf`, `load_word`: a word a walk starts from, one it wrote, one it loads;
- `same_of_covers`: what a walk changes;
- `hole_walk`: a walk leaves the hole alone;
- `Fr`: a run's effect, from the entry with the threads of its end (`likeAt`): the setup of the pool creates threads;
  `Fr.off`, `Fr.none`: it keeps all data memory but the runtime's own, which the C library may unmap;
- `rtPre_below`, `frame_step`, `frame_callStep`, `frame_own`, `rtPost_of_frame`: a callee's precondition, a walk's and a
  call's effect after a run, the bytes the runtime cannot take, and the function's `RtPost` from its run.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr (Frame Frame.ext Frame.mono Frame.none_at not_isNone_of_isSome
  scratchRet_iff scratch_iff stackOk_mapped inRange_num toNat_add_of_lt)

public section

/-- **A walk's leaves**, the direction flag as at its start. -/
theorem walk_df [Host] {k : Nat} {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat}
    (hp : NativeRustcX64.Placed code k) {i : Nat} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv)
    {env : Env} (hwf : env.WFRo) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) : Eventually (step1 Host.exe)
      (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st' ∧ st'.data.df = st.data.df) st :=
  walk_cases hp hw hwf hret hpc hm fun lf hlf _ h ↦ .done _ ⟨lf, hlf, h, h.1.df.trans hm.df.symm⟩

/-! ## Ranges -/

/-- A byte of a range, as its offset from the range's start. -/
theorem exists_of_inRange {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- The byte at offset `i` of a range. -/
theorem inRange_ofNat {a : BitVec 64} {n i : Nat} (hi : i < n) (h : i < 2 ^ 64) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  exact hi

/-- Two ranges that do not wrap around and have no common byte are apart. -/
theorem apart_of_inRange {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h : ∀ q, InRange a n q → ¬ InRange b k q) : Apart a n b k := by
  refine Classical.byContradiction fun hc ↦ ?_
  obtain ⟨q, h1, h2⟩ := common_of_not_apart hn hk hc
  exact h q ((Sym.inRange_iff ha).2 h1) ((Sym.inRange_iff hb).2 h2)

/-- A range's bytes are data memory when it is mapped. -/
theorem mapped_inRange {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := by
  obtain ⟨i, hi, rfl⟩ := exists_of_inRange hq
  exact h i hi

/-! ## A walk's environment -/

/-- **An environment whose writable regions `W` come first** is well formed when its regions are data memory that does
not wrap around, `W` pairwise apart and apart from the read-only ones `R`. -/
theorem wfro_split {env : Env} {W R : List (BitVec 64 × Nat)} (he : env.regions = W ++ R)
    (hro : ∀ r, r ∉ env.roRegions → r < (W ++ R).length → r < W.length)
    (hr : ∀ x ∈ W ++ R, NoWrap x.1 x.2 ∧ Mapped env.mem0 x.1 x.2)
    (hW : W.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2) (hWR : ∀ x ∈ W, ∀ y ∈ R, Apart x.1 x.2 y.1 y.2) :
    env.WFRo := by
  refine ⟨fun r b n h ↦ ?_, fun r b n h ↦ ?_, fun r r' b b' n n' hn hne h h' ↦ ?_⟩
  · rw [he] at h; exact (hr _ (List.mem_of_getElem? h)).1
  · rw [he] at h; exact (hr _ (List.mem_of_getElem? h)).2
  · rw [he] at h h'
    obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp h
    have hrW := hro r hn hl
    rw [List.getElem?_append_left hrW] at h
    by_cases hr' : r' < W.length
    · rw [List.getElem?_append_left hr'] at h'
      obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.mp h
      obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.mp h'
      rw [List.pairwise_iff_getElem] at hW
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := hW r r' h1 h2 hlt
        rw [e1, e2] at this
        exact this
      · have := hW r' r h2 h1 hlt
        rw [e1, e2] at this
        exact this.symm
    · rw [List.getElem?_append_right (by omega)] at h'
      exact hWR _ (List.mem_of_getElem? h) _ (List.mem_of_getElem? h')

/-- A number as a word and back. -/
theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A number below `2 ^ 64` and back. -/
theorem toNat_ofNat_lt {a : Nat} (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- A word at an address plus `0`. -/
theorem wz {d : DataMem} {a : BitVec 64} {w x : Nat} (h : WordAt d a w x) :
    WordAt d (a + BitVec.ofNat 64 0) w x := by rw [BitVec.add_zero]; exact h

/-- A word's byte, as the executor states it. -/
theorem byteOf_ofNat64 {v : Nat} (hv : v < 2 ^ 64) (i : Nat) :
    byteOf (BitVec.ofNat 64 v) i = UInt8.ofNat (v / 256 ^ i) := by
  unfold byteOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.pow_mul]

/-- Below `256 ^ w`, `w ≤ 8`, a number is below `2 ^ 64`. -/
theorem lt_two64 {v w : Nat} (hw : w ≤ 8) (h : v < 256 ^ w) : v < 2 ^ 64 :=
  Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.pow_le_pow_right (by decide) hw) (by decide))

variable [Kraken.Labels] {env : Env}

/-- **A word a walk starts from**: the bytes `Match.withKnownBytes` asks, from the word in the environment's
memory. -/
theorem known_word {r o w x : Nat} {v : Sym} (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) w x) (hw : w ≤ 8)
    (hv : v.eval env = BitVec.ofNat 64 x) :
    ∀ i < w, env.mem0.get? (env.base r + BitVec.ofNat 64 (o + i)) = some (byteOf (v.eval env) i) := by
  intro i hi
  have hx : x < 2 ^ 64 := lt_two64 hw (h.2 ▸ wordOf_lt_pow _ _ _)
  rw [← addr_add, h.byte hi, hv, byteOf_ofNat64 hx]

/-- **A word a walk wrote**: the low `w` bytes of one write of the value `v`, at `o` of region `r`. -/
theorem wordAt_leaf {Sy : SState} {m : MachineData} (hm : Match env Sy m) {r o w x n : Nat} {b : BitVec 64} {v : Sym}
    (hb : env.regions[r]? = some (b, n)) (ho : o + w ≤ n) (hw : w ≤ 8) (hx : x < 256 ^ w)
    (hv : v.eval env = BitVec.ofNat 64 x) (hf : ∀ i < w, findWrite r (o + i) Sy.mem = some (v, i)) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) w x := by
  refine wordAt_of_digits hx fun i hi ↦ ?_
  rw [addr_add, hm.mem r b n hb (o + i) (by omega)]
  unfold memByte
  rw [hf i hi]
  simp only
  rw [hv, byteOf_ofNat64 (lt_two64 hw hx)]

omit [Kraken.Labels] in
/-- **A word a walk loads.** -/
theorem load_word {r o x : Nat} (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 8 x) :
    env.load r o 8 = BitVec.ofNat 64 x := by
  have hx : x < 2 ^ 64 := lt_two64 (Nat.le_refl _) (h.2 ▸ wordOf_lt_pow _ _ _)
  have hbs : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 o)
      ((List.range 8).map (byteOf (BitVec.ofNat 64 x))) := by
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [h.byte hi, List.getElem_map, List.getElem_range, byteOf_ofNat64 hx]
  rw [Env.load_of_bytesAt (by simp) hbs]
  have := ofBytes_byteOf (BitVec.ofNat 64 x) 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  rw [this]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

omit [Kraken.Labels] in
/-- **The return address a walk loads**: the entry's, while memory keeps its 8 bytes. -/
theorem retOf_load {r o : Nat} {m : MachineData}
    (hmap : ∀ j < 8, (m.dmem.get? (rspOf m + BitVec.ofNat 64 j)).isSome)
    (h : ∀ j < 8, env.mem0.get? (env.base r + BitVec.ofNat 64 (o + j)) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 j)) : Int64.ofBitVec (env.load r o 8) = retOf m := by
  have hget : ∀ j < 8, m.dmem.get? (rspOf m + BitVec.ofNat 64 j) =
      some ((m.dmem.get? (rspOf m + BitVec.ofNat 64 j)).getD 0) := fun j hj ↦ by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hmap j hj)
    rw [hx, Option.getD_some]
  rw [retOf, loadInt_of_get? _ _ 8 _ hget, Option.getD_some]
  unfold Env.load
  congr 3
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [h j hj]

/-- A region's base as a symbolic value. -/
theorem ptr0_eval (env : Env) (r : Nat) : (Sym.ptr r 0).eval env = env.base r := by
  show env.base r + BitVec.ofInt 64 0 = _
  rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]

omit [Kraken.Labels] in
/-- A 64-bit sum. -/
theorem add_apply (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by simp [BinOp.apply, low, ext]

/-- `testl %r, %r; jne`: the branch is not taken when the low 32 bits are `0`. -/
theorem test32_eval (x : Sym) :
    (SBool.not (.cmp .eq .W32 (.bin .and .W32 x x) (.lit 0))).eval env = !((x.eval env).setWidth 32 == 0) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, Width.bits, BitVec.and_self]
  rw [show ∀ y : BitVec 32, BitVec.setWidth 32 (ext Width.W32 y) = y from fun y ↦ low_ext .W32 y]
  rfl

/-- Every write of `ws` lies in one of the ranges `L`: a region, an offset and a size. -/
@[expose] def covers (ws : List Write) (L : List (Nat × Nat × Nat)) : Bool :=
  ws.all fun w ↦ L.any fun x ↦ w.r == x.1 && (decide (x.2.1 ≤ w.off) && decide (w.off + w.n ≤ x.2.1 + x.2.2))

/-- **What a walk changes**: only the ranges that cover its writes. -/
theorem same_of_covers {Sy : SState} {m : MachineData} (hm : Match env Sy m) (hwf : env.WFRo)
    {L : List (Nat × Nat × Nat)} (hc : covers Sy.mem L = true) :
    SameOutside env.mem0 m.dmem
      (fun q ↦ ∃ x ∈ L, InRange (env.base x.1 + BitVec.ofNat 64 x.2.1) x.2.2 q) := by
  intro q hq
  refine hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq ?_
  obtain ⟨x, hx, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc w hw)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨e1, e2, e3⟩ := he
  refine ⟨x, hx, ?_⟩
  have hq64 := q.isLt
  have ha : (b + BitVec.ofNat 64 x.2.1).toNat = b.toNat + x.2.1 := toNat_add_ofNat _ _ (by omega)
  rw [← e1, Env.base_eq hb]
  unfold InRange
  rw [BitVec.toNat_sub, ha]
  omega

/-- **A walk leaves the hole alone**: it writes only its regions, which were data memory. -/
theorem hole_walk {Sy : SState} {d d' : MachineData} (hm : Match env Sy d') (hwf : env.WFRo)
    (he : env.mem0 = d.dmem) : HoleKept d d' := fun p _ h0 ↦ by
  rw [← he] at h0
  by_cases hin : ∃ (r : Nat) (b : BitVec 64) (sz : Nat), env.regions[r]? = some (b, sz) ∧
      b.toNat ≤ p.toNat ∧ p.toNat < b.toNat + sz
  · obtain ⟨r, b, sz, hb, h1, h2⟩ := hin
    have hmp := hwf.mapped r b sz hb (p.toNat - b.toNat) (by omega)
    rw [← Env.addr_in_ro hwf hb h1, Option.isNone_iff_eq_none.mp h0] at hmp
    cases hmp
  · rw [hm.outside p fun r b sz hb hc ↦ hin ⟨r, b, sz, hb, hc⟩]
    exact h0

/-! ## A run's effect on the runtime -/

/-- The memory of `σ` with the threads of `σ'`: a setup's entry, as its `RtPost` names it. -/
abbrev likeAt (σ σ' : RtState) : RtState := { σ with tls := σ'.tls, thr := σ'.thr }

/-- **A run's effect** from `σ`, `m` to `σ'`, `m'`, which gave the runtime nothing and may have created threads. -/
abbrev Fr (rt : Runtime) (σ σ' : RtState) (W : BitVec 64 → Prop) (m m' : MachineData) : Prop :=
  Frame rt (likeAt σ σ') σ' W (fun _ ↦ False) m m'

variable {rt : Runtime} {σ σa σ' τ : RtState} {V W G : BitVec 64 → Prop} {m m' : MachineData}

/-- **What a run keeps**: every byte of data memory that was none of the runtime's. The C library may unmap its own
pages. -/
theorem Fr.off (hf : Fr rt σ σ' W m m') : KeptOff σ.own m.dmem m'.dmem := fun p ho hm ↦
  hf.1 p (fun h ↦ h.elim ho id) hm

/-- A byte that is no data memory after a run was the runtime's, or none at its start. -/
theorem Fr.none (hf : Fr rt σ σ' W m m') {p : BitVec 64} (h : (m'.dmem.get? p).isNone) :
    σ.own p ∨ (m.dmem.get? p).isNone :=
  (Frame.none_at hf h).imp_left fun h ↦ h.elim id False.elim

omit [Kraken.Labels] in
/-- A change that unmaps nothing keeps what is asked of any run. -/
theorem kept_off {R : BitVec 64 → Prop} {d d' : DataMem} (h : Kept d d') : KeptOff R d d' := fun p _ ↦ h p

/-- A byte of data memory at the run's start, none of the runtime's then, is none of its at the end. -/
theorem frame_own (hf : Fr rt σ σ' W m m') {p : BitVec 64} (hm : (m.dmem.get? p).isSome) (ho : ¬ σ.own p) :
    ¬ σ'.own p := fun h ↦ by
  rcases hf.2.2.2.2.1 p h with h | h | h
  · exact ho h
  · exact not_isNone_of_isSome hm h
  · exact h

/-- What the runtime owns after a run was its own or not data memory. -/
theorem frame_new (hf : Fr rt σ σ' W m m') {p : BitVec 64} (h : σ'.own p) : σ.own p ∨ (m.dmem.get? p).isNone :=
  (hf.2.2.2.2.1 p h).imp_right fun h ↦ h.elim id False.elim

/-- **A callee's runtime precondition**, entered `j` bytes below the entry's RSP after a run. -/
theorem rtPre_below {T S j : Nat} (h : RtPre rt T σ m) (hf : Fr rt σ σ' W m m')
    (hr : rspOf m' = rspOf m - BitVec.ofNat 64 j) (hS : S + j ≤ T) : RtPre rt S σ' m' := by
  obtain ⟨⟨hT, htop, hmap⟩, -, -, hsc, -, hgo⟩ := id h
  have hj : (rspOf m - BitVec.ofNat 64 j).toNat = (rspOf m).toNat - j :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
  have hj2 : (rspOf m - BitVec.ofNat 64 j - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - j - S := by
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hj]; omega), hj]
  have hin : ∀ p, scratchRet m' S p → scratchRet m T p := fun p hp ↦ by
    rw [scratchRet_iff (by rw [hr, hj]; omega) (by rw [hr, hj]; omega), hr, hj] at hp
    rw [scratchRet_iff hT htop]
    omega
  have hkeep : ∀ p, scratchRet m T p → (m'.dmem.get? p).isSome := fun p hp ↦
    hf.off p (hsc p hp) (stackOk_mapped h.1 hp)
  refine ⟨⟨by rw [hr, hj]; omega, by rw [hr, hj]; omega, fun i hi ↦ hkeep _ ?_⟩, hf.2.1,
    hf.2.2.1, fun p hp ↦ frame_own hf (stackOk_mapped h.1 (hin p hp)) (hsc p (hin p hp)), hf.2.2.2.2.2.1,
    fun l hl i hi hp ↦ hgo l hl i hi (hin _ hp)⟩
  rw [scratchRet_iff hT htop, hr, toNat_add_of_lt (by rw [hj2]; omega), hj2]
  omega

/-- **A walk's writes** `W'` after a run: each in `V`, none of the runtime's then, none a GOT slot's. -/
theorem frame_step {W' : BitVec 64 → Prop} {d d' : MachineData} (hf : Fr rt σ σ' V m d)
    (hk : Kept d.dmem d'.dmem) (hw : SameOutside d.dmem d'.dmem W') (h : ∀ q, W' q → V q ∧ ¬ σ'.own q)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W' (gotAddr l + BitVec.ofNat 64 i)) : Fr rt σ σ' V m d' :=
  (hf.ext hk hw (fun q hq ↦ (h q hq).2) hg).mono (fun q hq ↦ hq.elim id fun hq ↦ (h q hq).1) fun _ h ↦ h

/-- **A call's effect** after a run: the call takes nothing but bytes of `V`. `τ` is the runtime that its `RtPost` starts from:
the memory of `σa`, and possibly later threads. -/
theorem frame_callOf {S : Nat} {d d' : MachineData} (hf : Fr rt σ σa V m d) (h : RtPost rt S τ σ' G d d')
    (hτ : τ.own = σa.own) (hng : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone)
    (hW : ∀ q, scratch d S q ∨ G q → V q) : Fr rt σ σ' V m d' := by
  refine ⟨fun p hp hm ↦ h.1.2 p (fun h' ↦ h'.elim (fun h' ↦ frame_own hf hm (fun h ↦ hp (.inl h)) (hτ ▸ h')) id)
    (hf.1 p hp hm), h.inv, h.apart, fun p hp ↦ ?_, fun p hp ↦ (hng p hp).imp_right .inl, h.got, rfl, rfl⟩
  refine (h.frame p fun h' ↦ hp ?_).trans (hf.2.2.2.1 p hp)
  rw [hτ] at h'
  rcases h' with h' | h' | h' | h'
  · exact (frame_new hf h').imp_right fun h ↦ .inr (.inr h)
  · exact .inr (.inl (hW p (.inl h')))
  · exact .inr (.inl (hW p (.inr h')))
  · exact (Fr.none hf h').imp_right fun h ↦ .inr (.inr h)

/-- **A call's effect** after a run, the call giving the runtime nothing. -/
theorem frame_callStep {S : Nat} {d d' : MachineData} (hf : Fr rt σ σa V m d) (h : RtPost rt S τ σ' G d d')
    (hng : NoGift σa σ' d) (hW : ∀ q, scratch d S q ∨ G q → V q) (hτ : τ.own = σa.own := by rfl) : Fr rt σ σ' V m d' :=
  frame_callOf hf h hτ (fun q hq ↦ (hng q hq).elim (frame_new hf) (Fr.none hf)) hW

/-- **The function's `RtPost` from its run**, which gave the runtime nothing: each byte it wrote is on the scratch
stack, one of `G`, the runtime's at the entry or not data memory there. -/
theorem rtPost_of_frame {S : Nat} (hs : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r)
    (hf : Fr rt σ σ' W m m') (hW : ∀ p, W p → scratch m S p ∨ G p ∨ σ.own p ∨ (m.dmem.get? p).isNone) :
    RtPost rt S (likeAt σ σ') σ' G m m' :=
  ⟨⟨hs, hf.1⟩, hf.2.1, hf.2.2.1, fun p hp ↦ hf.2.2.2.1 p fun h ↦ hp (by
      rcases h with h | h | h | h
      · exact .inl h
      · rcases hW p h with h | h | h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inl h
        · exact .inr (.inr (.inr h))
      · exact h.elim
      · exact .inr (.inr (.inr h))),
    fun p hp ↦ (hf.2.2.2.2.1 p hp).imp_right fun h ↦ h.imp_right False.elim, hf.2.2.2.2.2.1, rfl, rfl⟩

end

end ProverAsm.Runtime.X64.PoolInit
