module

public import ProverAsm.Bus.X64.Table.Jobs.Share
public import ProverAsm.Bus.X64.Table.Jobs.Turn
public import ProverAsm.Bus.X64.ProductsInto.Facts
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::fold_and_message`: its memory as the code meets it

`FoldJob.slotTasks` is the job as `SlotTasks`, `fold_ok` what it shows of its bytes. From the memory of a claim's entry: the words of the chain (`Fd.word`), the objects
(`Fd.obj`), the front's and the head's words (`Fd.ft`, `Fd.hd`), a task's bytes (`Fd.tk`), and the accumulators of a slot (`slot_start`, `slot_end`).
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Model.Table ProverAsm.Bus.X64.Table.Fold
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb coef half)

@[expose] public section

/-- **The job as tasks that fold into slots.** -/
def FoldJob.slotTasks [Kraken.Labels] (y : FoldJob) : SlotTasks where
  R := InRegions y.objs
  K := y.K
  P t q := ∃ v ∈ y.taskVecs t, InRange (y.vec v) 192 q
  New t d := ∀ v ∈ y.taskVecs t, X8At d (y.vec v) ((foldAndMessage y.s y.state y.r y.half y.eqr.toArray y.atOne).1 v)

/-- The job's objects, for the code of worker `w`'s claims. -/
def FoldJob.hd (y : FoldJob) (w : Nat) : Hd where
  mrc := y.mrc
  fcl := y.fcl
  vw := y.chunks
  wA := y.widthA
  bA := y.blocksA
  r := y.rA
  eP := y.eqrP
  aO := y.atOneA
  sl := y.slot w
  b j := y.vec (j * y.quarter)
  w := y.s.width
  m := y.s.groups.length
  blocks := y.blocks
  el := y.eqr.length
  one := y.atOne

def FoldJob.ft [Kraken.Labels] (y : FoldJob) (tb : BitVec 64) (w : Nat) : Ft where
  data := y.data
  view := y.view
  run := y.run
  slots := y.slots
  num := tb + addrOf workerIdDtpoffLabel
  T := y.T
  wk := w

end

public section

/-! ## Elements in memory -/

/-- **A vector of `F192`s in memory**, limb by limb. -/
theorem esAt_limbs {d : DataMem} {a : BitVec 64} {xs : List E} (h : EsAt d a xs) :
    ∃ f : Nat → F192, ∀ i (hi : i < xs.length), (∀ c < 3, WAt d a (24 * i + 8 * c) (limb (f i) c)) ∧ (f i).toE = xs[i] := by
  refine ⟨fun i ↦ ⟨((xs.getD i 0).limb 0).lane.toBitVec, ((xs.getD i 0).limb 1).lane.toBitVec, ((xs.getD i 0).limb 2).lane.toBitVec⟩, fun i hi ↦ ⟨fun c hc t ht ↦ ?_, ?_⟩⟩
  · have hx := ProductsInto.inBytes_getElem? xs hi hc ht
    obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hx
    rw [Nat.add_assoc, h.2 _ hl, he]
    have hg : xs.getD i 0 = xs[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    dsimp only
    rw [hg]
    interval_cases c <;> rfl
  · have hg : xs.getD i 0 = xs[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    dsimp only
    rw [hg]
    rfl

theorem wAt_of_wordAt {d : DataMem} {a : BitVec 64} {o v : Nat} (h : WordAt d (off a o) 8 v) : WAt d a o (BitVec.ofNat 64 v) := fun t ht ↦ by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  refine (h.byte ht).trans (congrArg some (UInt8.toNat_inj.mp ?_))
  simp only [Sym.byteOf, UInt8.toNat_ofNat', BitVec.toNat_ofNat]
  interval_cases t <;> omega

/-- The unreduced elements that memory holds are the words'. -/
theorem prodW_inj {d : DataMem} {a : BitVec 64} {u u' : Nat → F192Unreduced} (h : ProdW d a u) (h' : ProdW d a u') {l : Nat} (hl : l < 8) : u l = u' l := by
  have hh : ∀ c < 3, ∀ g, half g (coef (u l) c) = half g (coef (u' l) c) := fun c hc g ↦ (h l hl c hc g).word.symm.trans (h' l hl c hc g).word
  have hc : ∀ x y : BitVec 128, (∀ g, half g x = half g y) → x = y := fun x y hg ↦ by
    have h0 : x.setWidth 64 = y.setWidth 64 := hg false
    have h1 : (x >>> 64).setWidth 64 = (y >>> 64).setWidth 64 := hg true
    have e0 := congrArg BitVec.toNat h0
    have e1 := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at e0 e1
    apply BitVec.eq_of_toNat_eq
    have := x.isLt
    have := y.isLt
    omega
  have k0 := hc _ _ (hh 0 (by decide))
  have k1 := hc _ _ (hh 1 (by decide))
  have k2 := hc _ _ (hh 2 (by decide))
  show (⟨(u l).d0, (u l).d1, (u l).d2⟩ : F192Unreduced) = ⟨(u' l).d0, (u' l).d1, (u' l).d2⟩
  congr 1

/-- Two ranges without a byte in common are apart. -/
theorem apart_of_disj {a b : BitVec 64} {n m : Nat} (ha : NoWrap a n) (hb : NoWrap b m) (hn : 0 < n) (hm : 0 < m) (h : ∀ q, InRange a n q → ¬ InRange b m q) : Apart a n b m := by
  unfold Apart
  by_contra hc
  rcases Nat.le_total a.toNat b.toNat with hl | hl
  · exact h b ((Sym.inRange_iff ha).2 (by omega)) ((Sym.inRange_iff hb).2 (by omega))
  · exact h a ((Sym.inRange_iff ha).2 (by omega)) ((Sym.inRange_iff hb).2 (by omega))

/-! ## The job's bytes -/

theorem FoldJob.taskVecs_eq (y : FoldJob) (t : Nat) : y.taskVecs t = pairVecs y.s.width y.blocks foldBlocks t := rfl

/-- **The job is one of tasks that fold into slots.** -/
theorem fold_ok [Host] {y : FoldJob} {J : BitVec 64 → Prop} {e : DataMem} (hi : y.In e) (hp : Places y.T (taskCount y.blocks foldBlocks) J y.objs y.slotV y.own) (hT : 0 < y.T) :
    y.slotTasks.Ok y.T (taskCount y.blocks foldBlocks) J e := by
  have use := fold_use y J e hi hp
  have own : ∀ t < taskCount y.blocks foldBlocks, ∀ q, y.slotTasks.P t q → J q ∧ ¬ HeapGot q ∧ ¬ InRegions y.objs q ∧ ∀ w < y.T, ¬ y.slotV w q := fun t ht q hq ↦
    hp.own ⟨t, t + 1, 0⟩ ⟨Nat.lt_succ_self t, ht, hT⟩ q ⟨t, mem_tasksOf.2 (by dsimp only; omega), hq⟩
  have mem : workerIdx ∈ y.objs := List.mem_of_getElem? (i := 12) rfl
  refine
    { noBlock := fun _ _ ↦ rfl
      reads := fun q hq ↦ ⟨hp.read q hq, fun w hw hv ↦ (hp.slot w hw q hv).2.2 hq, fun t ht h ↦ (own t ht q h).2.2.1 hq⟩
      slot := fun w hw q hq ↦ ⟨(hp.slot w hw q hq).1, fun w' hw' hq' ↦ stride_mine hi.slotsEnd hw hw' (by decide) hq hq'⟩
      own := fun t ht q hq ↦ ⟨(own t ht q hq).1, (own t ht q hq).2.2.2, fun s hs hq' ↦ ?_⟩
      got := fun q hq ↦ ⟨fun w hw h ↦ (hp.slot w hw q h).2.1 hq, fun t ht h ↦ (own t ht q h).2.1 hq⟩
      new := fun t ht d d' h hd v hv ↦ x8At_agree (h v hv) fun q hq ↦ hd q ⟨v, hv, hq⟩
      keep := fun w ks d d' h hd ↦ use.keep w ks d d' h fun q hq ↦ hd q (hq.elim id fun hq ↦ ?_)
      init := fun w hw ↦ (use.init w hw).2
      idx := ⟨hp.noWrap _ mem, fun q hq ↦ ⟨_, mem, hq⟩, hi.idx⟩ }
  · obtain ⟨v, hv, hq⟩ := hq
    obtain ⟨v', hv', hq'⟩ := hq'
    have b := pairVecs_lt hv
    have b' := pairVecs_lt hv'
    have : v = v' := stride_mine hi.stateEnd (by show v < 4 * y.quarter; unfold FoldJob.quarter; omega)
      (by show v' < 4 * y.quarter; unfold FoldJob.quarter; omega) (Nat.le_refl _) hq hq'
    subst this
    exact pair_unique hv' hv
  · obtain ⟨b, hb, -⟩ := hq
    cases hb

/-! ## The memory of a claim's entry -/

/-- Claim `c` of the job as a stretch of code. -/
abbrev FoldJob.cx [Host] (y : FoldJob) (S : Nat) (tb : BitVec 64) (c : Claim) (m : MachineData) : Cx := ofClaim y.slotTasks S 2080 tb c m

theorem off_off' (a : BitVec 64) (o p : Nat) : off (off a o) p = off a (o + p) := by
  simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem off_zero' (a : BitVec 64) : off a 0 = a := BitVec.add_zero a

theorem FoldJob.vec_add (y : FoldJob) (a b : Nat) : off (y.vec a) (192 * b) = y.vec (a + b) := by
  rw [FoldJob.vec, off_off', ← Nat.mul_add]
  rfl

theorem FoldJob.quarter_eq (y : FoldJob) : y.quarter = y.blocks * y.s.width := rfl

theorem FoldJob.In.blocksPos [Kraken.Labels] {y : FoldJob} {e : DataMem} (hi : y.In e) : 0 < y.blocks := by
  have := hi.large
  unfold FoldJob.blocks
  omega

theorem FoldJob.In.vecNat [Kraken.Labels] {y : FoldJob} {e : DataMem} (hi : y.In e) {v : Nat} (hv : v < 4 * y.quarter) : (y.vec v).toNat = y.base.toNat + 192 * v := by
  have := hi.stateEnd
  unfold NoWrap at this
  exact ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)

section
variable [Host] {y : FoldJob} {J : BitVec 64 → Prop} {e : DataMem} {S n : Nat} {tb : BitVec 64} {c : Claim} {m : MachineData}

theorem fd_obj (hp : Places y.T (taskCount y.blocks foldBlocks) J y.objs y.slotV y.own) {k : Nat} {r : BitVec 64 × Nat} (hr : y.objs[k]? = some r) {o l : Nat} (h0 : 0 < l) (hl : o + l ≤ r.2) :
    Obj (y.cx S tb c m) (off r.1 o) l := by
  have hm := List.mem_of_getElem? hr
  have hw := hp.noWrap r hm
  unfold NoWrap at hw
  refine ⟨?_, h0, fun i hi ↦ Or.inl ⟨r, hm, inRange_at r.1 (by omega) (by omega)⟩⟩
  unfold NoWrap
  have : (off r.1 o).toNat = r.1.toNat + o := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  omega

theorem fd_obj0 (hp : Places y.T (taskCount y.blocks foldBlocks) J y.objs y.slotV y.own) {k : Nat} {a : BitVec 64} {l : Nat} (hr : y.objs[k]? = some (a, l)) (h0 : 0 < l) : Obj (y.cx S tb c m) a l := by
  have := fd_obj (S := S) (tb := tb) (c := c) (m := m) hp hr (o := 0) h0 (by dsimp only; omega)
  rwa [off_zero'] at this

/-- A byte of an object, as at the dispatch's start. -/
theorem fd_get {B : BitVec 64 → Prop} {data : BitVec 64} (E : Entry y.slotTasks S y.T n B e data tb c m) {k : Nat} {a : BitVec 64} {l i : Nat} (hr : y.objs[k]? = some (a, l)) (hi : i < l) (hl : l ≤ 2 ^ 64) :
    m.dmem.get? (a + BitVec.ofNat 64 i) = e.get? (a + BitVec.ofNat 64 i) := E.reads _ (.inl ⟨_, List.mem_of_getElem? hr, inRange_ofNat hi hl⟩)

/-- **A word of the chain.** -/
theorem fd_num (hi : y.In e) {B : BitVec 64 → Prop} {data : BitVec 64} (E : Entry y.slotTasks S y.T n B e data tb c m) (k : Nat) {a : BitVec 64} {ws : List Nat} (hk : y.chain[k]? = some (a, ws))
    (hl : ws.length ≤ 12) (i : Nat) {v : Nat} (hv : ws[i]? = some v) : WAt m.dmem a (8 * i) (BitVec.ofNat 64 v) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hv
  have hw := wAt_of_wordAt (hi.words _ (List.mem_of_getElem? hk) i hlt)
  refine hw.of_agree fun t ht ↦ E.reads _ (.inl ⟨(a, 8 * ws.length), ?_, inRange_ofNat (by dsimp only at hlt ⊢; omega) (by dsimp only; omega)⟩)
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_of_getElem? hk, rfl⟩))

theorem fd_addr (hi : y.In e) {B : BitVec 64 → Prop} {data : BitVec 64} (E : Entry y.slotTasks S y.T n B e data tb c m) (k : Nat) {a : BitVec 64} {ws : List Nat} (hk : y.chain[k]? = some (a, ws))
    (hl : ws.length ≤ 12) (i : Nat) {v : BitVec 64} (hv : ws[i]? = some v.toNat) : WAt m.dmem a (8 * i) v := by
  have := fd_num hi E k hk hl i hv
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- **What the front finds.** -/
theorem fd_ft (hi : y.In e) (hp : Places y.T (taskCount y.blocks foldBlocks) J y.objs y.slotV y.own) {B : BitVec 64 → Prop} {data : BitVec 64} (E : Entry y.slotTasks S y.T n B e data tb c m) :
    FtMem (y.cx S tb c m) (y.hd c.worker) (y.ft tb c.worker) := by
  have hw := E.claim.2.2
  have hs := hi.slotsEnd
  unfold NoWrap at hs
  have h1 : 896 * c.worker + 896 ≤ 896 * y.T := by omega
  have es : (y.slot c.worker).toNat = y.slots.toNat + 896 * c.worker := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  obtain ⟨g1, g2⟩ := E.got "memset" (by simp [runtimeSyms]) (by decide)
  have g1' : WAt m.dmem (gotAddr "memset") 0 (BitVec.ofNat 64 (Kraken.label! "memset").toBitVec.toNat) := wAt_of_wordAt (by rw [off_zero']; exact g1)
  refine ⟨fd_obj0 hp (k := 0) rfl (by decide), fd_obj0 hp (k := 1) rfl (by decide), fd_obj0 hp (k := 2) rfl (by decide), ⟨E.num.noWrap, by decide, fun i hi ↦ Or.inr (.inl (inRange_ofNat hi (by decide)))⟩,
    ⟨g2, by decide, fun i hi ↦ Or.inr (.inr ⟨"memset", by simp [runtimeSyms], by decide, inRange_ofNat hi (by decide)⟩)⟩, ⟨?_, by decide, fun i hi ↦ Or.inl (inRange_ofNat hi (by decide))⟩,
    fd_addr hi E 0 rfl (by simp) 0 rfl, fd_addr hi E 0 rfl (by simp) 1 rfl, fd_addr hi E 1 rfl (by simp) 0 rfl, fd_num hi E 1 rfl (by simp) 1 rfl, fd_num hi E 1 rfl (by simp) 2 rfl,
    fd_addr hi E 2 rfl (by simp) 0 rfl, wAt_of_wordAt (by rw [off_zero']; exact E.num.word), ?_, hw, by show y.T < _; omega, rfl, ?_⟩
  · show NoWrap (y.slot c.worker) 800
    unfold NoWrap
    omega
  · rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at g1'
  · show (y.slot c.worker).toNat % 32 = 0
    have := hi.slotsAlign
    omega

/-- **What the head of a task finds.** -/
theorem fd_hd (hi : y.In e) (hp : Places y.T (taskCount y.blocks foldBlocks) J y.objs y.slotV y.own) {B : BitVec 64 → Prop} {data : BitVec 64} (E : Entry y.slotTasks S y.T n B e data tb c m) :
    HdMem (y.cx S tb c m) (y.hd c.worker) := by
  have hv : ∀ j < 4, (y.chain[4]? = some (y.chunks, (List.range 4).flatMap fun j ↦ [(y.vec (j * y.quarter)).toNat, foldBlocks * y.s.width, y.quarter])) := fun _ _ ↦ rfl
  have hv := hv 0 (by decide)
  refine ⟨fd_obj0 hp (k := 3) rfl (by decide), fd_obj0 hp (k := 4) rfl (by decide), fd_obj0 hp (k := 5) rfl (by decide), fd_obj0 hp (k := 6) rfl (by decide), fd_obj0 hp (k := 7) rfl (by decide),
    fd_addr hi E 3 rfl (by simp) 0 rfl, fd_addr hi E 3 rfl (by simp) 1 rfl, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fd_addr hi E 5 rfl (by simp) 0 rfl, fd_addr hi E 5 rfl (by simp) 1 rfl,
    fd_addr hi E 5 rfl (by simp) 2 rfl, fd_addr hi E 5 rfl (by simp) 3 rfl, fd_num hi E 5 rfl (by simp) 4 rfl, fd_addr hi E 5 rfl (by simp) 5 rfl, fd_num hi E 6 rfl (by simp) 0 rfl,
    fd_num hi E 7 rfl (by simp) 0 rfl, rfl, ?_⟩
  · interval_cases j
    exacts [fd_addr hi E 4 hv (by simp) 0 rfl, fd_addr hi E 4 hv (by simp) 3 rfl, fd_addr hi E 4 hv (by simp) 6 rfl, fd_addr hi E 4 hv (by simp) 9 rfl]
  · interval_cases j
    exacts [fd_num hi E 4 hv (by simp) 1 rfl, fd_num hi E 4 hv (by simp) 4 rfl, fd_num hi E 4 hv (by simp) 7 rfl, fd_num hi E 4 hv (by simp) 10 rfl]
  · interval_cases j
    exacts [fd_num hi E 4 hv (by simp) 2 rfl, fd_num hi E 4 hv (by simp) 5 rfl, fd_num hi E 4 hv (by simp) 8 rfl, fd_num hi E 4 hv (by simp) 11 rfl]
  · have := hi.stateEnd
    unfold NoWrap at this
    have q0 : 0 < y.quarter := Nat.mul_pos hi.blocksPos (by unfold Summand.width; omega)
    show 192 * y.quarter < 2 ^ 64
    omega

omit [Host] in
/-- Vector `v` of the task's part of the lower quarter `j`. -/
theorem task_vec {t j v : Nat} (hj : j < 2) (hv : v < (y.hd c.worker).nb t * y.s.width) : j * y.quarter + 32 * t * y.s.width + v ∈ y.taskVecs t := by
  have hw : 0 < y.s.width := by unfold Summand.width; omega
  have hk : v / y.s.width < min 32 (y.blocks - 32 * t) := (Nat.div_lt_iff_lt_mul hw).2 hv
  have he := Nat.div_add_mod v y.s.width
  have hm := Nat.mod_lt v hw
  generalize v / y.s.width = a at hk he
  generalize v % y.s.width = b at he hm
  simp only [FoldJob.taskVecs, taskRange, foldBlocks, List.mem_flatMap, List.mem_range'_1, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨32 * t + a, by omega, b, hm, ?_⟩
  have e : (32 * t + a) * y.s.width + b = 32 * t * y.s.width + v := by rw [Nat.add_mul, Nat.mul_comm a]; omega
  interval_cases j
  · left; omega
  · right; rw [Nat.add_mul, y.quarter_eq, Nat.one_mul]; omega

omit [Host] in
/-- Every vector of a task is in one of the two parts. -/
theorem vec_task {t v : Nat} (hv : v ∈ y.taskVecs t) : ∃ j < 2, ∃ i < (y.hd c.worker).nb t * y.s.width, v = j * y.quarter + 32 * t * y.s.width + i := by
  obtain ⟨j, hj, b, d, h1, h2, hb, hd, rfl⟩ := mem_pairVecs (show v ∈ pairVecs y.s.width y.blocks foldBlocks t from hv)
  have h1 : t * 32 ≤ b := h1
  have h2 : b < (t + 1) * 32 := h2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 32 * t ≤ b by omega)
  refine ⟨j, hj, k * y.s.width + d, ?_, ?_⟩
  · have hk : k + 1 ≤ min 32 (y.blocks - 32 * t) := by omega
    have := Nat.mul_le_mul_right y.s.width hk
    rw [Nat.add_mul, Nat.one_mul] at this
    exact Nat.lt_of_lt_of_le (by omega) this
  · rw [y.quarter_eq, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
    omega

omit [Host] in
theorem FoldJob.hd_width (w : Nat) : (y.hd w).w = y.s.width := rfl

omit [Host] in
/-- A task's part of the lower quarter `j`. -/
theorem part_eq {t : Nat} (w : Nat) (j : Nat) : off ((y.hd w).b j) (192 * (32 * t * y.s.width)) = y.vec (j * y.quarter + 32 * t * y.s.width) := y.vec_add _ _

omit [Host] in
theorem part_le {t : Nat} (ht : 32 * t < y.blocks) : 32 * t * y.s.width + (y.hd c.worker).nb t * y.s.width ≤ y.quarter := by
  rw [← Nat.add_mul]
  refine Nat.mul_le_mul_right _ ?_
  show 32 * t + min 32 (y.blocks - 32 * t) ≤ y.blocks
  omega

end

end

end ProverAsm.Bus.X64.Table
